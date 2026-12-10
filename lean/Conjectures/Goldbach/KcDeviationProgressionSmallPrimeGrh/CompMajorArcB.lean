import Mathlib
import Main
import Conjectures.Goldbach.FourthEnergy
import Conjectures.Goldbach.VinogradovPolylogMinorSaving
import Conjectures.Goldbach.MajorArcAbelApproximation
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.KcDeviationSmallPrimeComparison.A
import Conjectures.Goldbach.KcDeviationSmallPrimeComparison.B
import Conjectures.Goldbach.KcDeviationProgressionSmallPrimeGrh.CompArithAndSieve
import Conjectures.Goldbach.KcDeviationProgressionSmallPrimeGrh.CompMajorArcA

namespace KcProgComp

open Finset Real Complex
open scoped BigOperators Classical

/-! ### Part 6b: Major-arc approximation for `gAP` -/

set_option maxHeartbeats 800000 in
/-- Major-arc approximation for `expo (x / D) (gAP D c x) (a / q + γ)`. -/
lemma major_approx_gAP (A_nat K_err : ℕ) (hA : 1 ≤ A_nat) :
    ∃ X0 : ℕ, 16 ≤ X0 ∧ ∀ x : ℕ, X0 ≤ x →
      ∀ D c : ℕ, 2 ≤ D → (D : ℝ) ≤ (2 * Real.log (x : ℝ)) ^ A_nat → 1 ≤ c → c < D → Nat.Coprime c D →
      ∀ q a : ℕ, 1 ≤ q → q ≤ Q_AP A_nat x → Nat.Coprime a q →
      ∀ γ : ℝ, |γ| ≤ (Q_AP A_nat x : ℝ) / ((q : ℝ) * ((x / D : ℕ) : ℝ)) →
      ‖KcSPC.expo (x / D) (gAP D c x) ((a : ℝ) / (q : ℝ) + γ) -
          mcoefAP D c q a * (KcSPC.eF (-γ) * KcSPC.Kf (J_AP D c x) γ)‖ ≤
        ((x / D : ℕ) : ℝ) / (Real.log (x : ℝ)) ^ K_err := by
  obtain ⟨Cg, hCg, hGrh⟩ := Conjectures.Goldbach.GrhProgressionError
    (fun Q _ χ s h1 h2 h3 => LFunction_eq_zero_re Q χ s h1 h2 h3)
  set B0 := B0N A_nat
  let Kbig : ℝ := 200 * (Cg + 10) * (2 : ℝ) ^ (2 * A_nat) * (4 : ℝ) ^ (2 * B0)
  let Ptot : ℕ := 2 * B0 + 2 * A_nat + K_err + 10
  have hev1 := ev_polylog_le_sqrt Kbig Ptot
  have hev2 := ev_polylog_le_sqrt (4 * (2 : ℝ) ^ A_nat * (4 : ℝ) ^ B0) (A_nat + B0 + 4)
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.mp (hev1.and (hev2.and (Filter.eventually_ge_atTop (16 : ℝ))))
  refine ⟨max (Nat.ceil X1) 16, le_max_right _ _, ?_⟩
  intro x hx D c hD2 hDL hc1 hcD hc_cop q a hq1 hqQ ha γ hγ
  have hx16 : 16 ≤ x := le_trans (le_max_right _ _) hx
  have hxX1 : X1 ≤ (x : ℝ) := (Nat.le_ceil X1).trans (by exact_mod_cast le_trans (le_max_left _ _) hx)
  obtain ⟨hK_bd, h8_bd, hx16R⟩ := hX1 (x : ℝ) hxX1
  set L : ℝ := Real.log (x : ℝ)
  set s : ℝ := Real.sqrt (x : ℝ)
  set Q := Q_AP A_nat x
  set X := x / D
  set J := J_AP D c x
  have hx0 : (0 : ℝ) < x := by linarith
  have hL1 : 1 ≤ L := by
    rw [Real.le_log_iff_exp_le hx0]; linarith [Real.exp_one_lt_d9]
  have hs1 : 1 ≤ s := by
    rw [Real.le_sqrt (by norm_num) hx0.le]; linarith
  have hss : s * s = (x : ℝ) := Real.mul_self_sqrt hx0.le
  have hDL' : (D : ℝ) ≤ (2 : ℝ) ^ A_nat * L ^ A_nat := by
    rwa [mul_pow] at hDL
  have hQ_le : (Q : ℝ) ≤ (4 * L) ^ B0 := Q_AP_le_pow A_nat x hx16
  have hQ_le' : (Q : ℝ) ≤ (4 : ℝ) ^ B0 * L ^ B0 := by rw [← mul_pow]; exact hQ_le
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq1
  have hqQ_R : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
  have hQ1 : (1 : ℝ) ≤ Q := le_trans (by exact_mod_cast hq1) hqQ_R
  have hDQ_le_s : 4 * (D : ℝ) * (Q : ℝ) ≤ s := by
    have h1 : 4 * (D : ℝ) * (Q : ℝ) ≤ 4 * (2 : ℝ) ^ A_nat * (4 : ℝ) ^ B0 * L ^ (A_nat + B0) := by
      calc 4 * (D : ℝ) * (Q : ℝ)
          ≤ 4 * ((2 : ℝ) ^ A_nat * L ^ A_nat) * ((4 : ℝ) ^ B0 * L ^ B0) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hDL' (by norm_num)) hQ_le' (by positivity) (by positivity)
        _ = 4 * (2 : ℝ) ^ A_nat * (4 : ℝ) ^ B0 * L ^ (A_nat + B0) := by rw [pow_add]; ring
    have h2 : L ^ (A_nat + B0) ≤ L ^ (A_nat + B0 + 4) := pow_le_pow_right₀ hL1 (by omega)
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans h8_bd)
  have hX_ge_2Q : 2 * (Q : ℝ) ≤ (X : ℝ) := by
    have hx_lt : (x : ℝ) < ((X : ℝ) + 1) * (D : ℝ) := by
      have : x < (x / D + 1) * D := by
        have := Nat.lt_div_mul_add (a := x) (by omega : 0 < D); rw [add_mul, one_mul]; omega
      exact_mod_cast this
    have h4DQ : 4 * (D : ℝ) * (Q : ℝ) ≤ (x : ℝ) := by nlinarith only [hDQ_le_s, hss, hs1]
    nlinarith only [hx_lt, h4DQ, hDpos, hQ1]
  have hX1_pos : 1 ≤ X := by
    have : (1 : ℝ) ≤ X := by linarith
    exact_mod_cast this
  have hXpos : (0 : ℝ) < X := by exact_mod_cast hX1_pos
  have hx_le_2DX : (x : ℝ) ≤ 2 * (D : ℝ) * (X : ℝ) := by
    have h1 : (x : ℝ) < ((X : ℝ) + 1) * (D : ℝ) := by
      have : x < (x / D + 1) * D := by
        have := Nat.lt_div_mul_add (a := x) (by omega : 0 < D); rw [add_mul, one_mul]; omega
      exact_mod_cast this
    have hX1R : (1 : ℝ) ≤ X := by exact_mod_cast hX1_pos
    nlinarith only [h1, hX1R, hDpos]
  have hJ_le_2X : (J : ℝ) ≤ 2 * (X : ℝ) := by
    have h1 : (J : ℝ) ≤ (X : ℝ) + 1 := by exact_mod_cast J_AP_le_div_add_one D c x
    have hX1R : (1 : ℝ) ≤ X := by exact_mod_cast hX1_pos
    linarith
  have hXγ : (X : ℝ) * |γ| ≤ (Q : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hγ hXpos.le
    rw [show (X : ℝ) * ((Q : ℝ) / ((q : ℝ) * (X : ℝ))) = (Q : ℝ) / (q : ℝ) by field_simp [hXpos.ne', hqpos.ne']] at h1
    exact h1.trans (div_le_self (by positivity) (by exact_mod_cast hq1))
  have h2qDx_le : 2 * ((q * D : ℕ) : ℝ) * (x : ℝ) ≤ (x : ℝ) ^ 2 := by
    push_cast
    have h1 : 2 * (q : ℝ) * (D : ℝ) ≤ (x : ℝ) := by
      have hqD : (q : ℝ) * (D : ℝ) ≤ (Q : ℝ) * (D : ℝ) := mul_le_mul_of_nonneg_right hqQ_R hDpos.le
      nlinarith only [hqD, hDQ_le_s, hss, hs1]
    nlinarith only [h1, hx0]
  have hlog_2qDx : Real.log (2 * ((q * D : ℕ) : ℝ) * (x : ℝ)) ≤ 2 * L := by
    have h1 := Real.log_le_log (by positivity) h2qDx_le
    rw [Real.log_pow, Nat.cast_ofNat] at h1; exact h1
  set E_ap : ℝ := Cg * s * (2 * L) ^ 2 + s * (2 * L) * L + (D : ℝ) + 2
  have hE_ap_nn : 0 ≤ E_ap := by positivity
  have hP_split : ∑ j ∈ Finset.range J, (KcSPC.w (c + j * D) : ℂ) * KcSPC.eF ((j : ℝ) * ((a : ℝ) / (q : ℝ) + γ)) =
      ∑ r ∈ Finset.range q, KcSPC.eF (((r * a : ℕ) : ℝ) / (q : ℝ)) *
        (∑ j ∈ Finset.range J, ((if j % q = r then KcSPC.w (c + j * D) else 0 : ℝ) : ℂ) * KcSPC.eF ((j : ℝ) * γ)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmod_mem : j % q ∈ Finset.range q := Finset.mem_range.mpr (Nat.mod_lt j (by omega))
    rw [Finset.sum_eq_single_of_mem (j % q) hmod_mem]
    · simp only [↓reduceIte]
      have he : KcSPC.eF ((j : ℝ) * ((a : ℝ) / (q : ℝ) + γ)) =
          KcSPC.eF ((((j % q) * a : ℕ) : ℝ) / (q : ℝ)) * KcSPC.eF ((j : ℝ) * γ) := by
        rw [mul_add, KcSPC.major_eF_add]
        congr 1
        have hdm := Nat.div_add_mod j q
        have hdiff : (j : ℝ) * ((a : ℝ) / (q : ℝ)) =
            ((((j % q) * a : ℕ) : ℝ) / (q : ℝ)) + (((j / q * a : ℕ) : ℤ) : ℝ) := by
          have hdmR : (q : ℝ) * (j / q : ℕ) + (j % q : ℕ) = (j : ℝ) := by exact_mod_cast hdm
          simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
          field_simp [hqpos.ne']
          linear_combination -(a : ℝ) * hdmR
        rw [hdiff, KcSPC.major_eF_add_int]
      rw [he]; ring
    · intro r _ hr; simp [Ne.symm hr]
  have hcop_r : ∀ r ∈ (Finset.range q).filter (fun r => Nat.Coprime (c + r * D) q),
      ‖(∑ j ∈ Finset.range J, ((if j % q = r then KcSPC.w (c + j * D) else 0 : ℝ) : ℂ) * KcSPC.eF ((j : ℝ) * γ)) -
          (((D : ℝ) / (Nat.totient (q * D) : ℝ) : ℝ) : ℂ) * (KcSPC.eF (-γ) * KcSPC.Kf J γ)‖ ≤
        E_ap * (1 + 2 * Real.pi * (J : ℝ) * |γ|) := by
    intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hr_lt, hr_cop⟩
    rw [Finset.mem_range] at hr_lt
    have hr_lt_qD : c + r * D < q * D := by
      have h1 : (r + 1) * D ≤ q * D := Nat.mul_le_mul_right D hr_lt
      rw [add_mul, one_mul] at h1; omega
    have hr_cop_qD : Nat.Coprime (c + r * D) (q * D) := by
      refine hr_cop.mul_right ?_
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, add_comm,
        Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hcD]
      exact hc_cop.gcd_eq_one
    refine abel_ap_class J (fun j => if j % q = r then KcSPC.w (c + j * D) else 0)
      ((D : ℝ) / (Nat.totient (q * D) : ℝ)) γ E_ap hE_ap_nn ?_
    intro m hm
    have hm_cond := (mem_range_J_AP_iff D c x m (by omega) hc1).mpr hm
    set M_m := c + m * D
    have hMm_le : M_m ≤ x := hm_cond.2
    have hsum_eq : ∑ j ∈ Finset.range (m + 1), (if j % q = r then KcSPC.w (c + j * D) else 0) =
        ∑ k ∈ (Finset.range (M_m + 1)).filter (fun k => k % (q * D) = c + r * D), KcSPC.w k := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun j _ => c + j * D) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
        refine ⟨by have : j * D ≤ m * D := Nat.mul_le_mul_right D (by omega); omega, ?_⟩
        have hdm := Nat.div_add_mod j q
        have hjeq : c + j * D = (c + r * D) + (q * D) * (j / q) := by
          rw [← hj.2]
          calc c + j * D = c + (q * (j / q) + j % q) * D := by rw [hdm]
            _ = (c + (j % q) * D) + (q * D) * (j / q) := by ring
        rw [hjeq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_lt_qD]
      · intro j1 _ j2 _ heq
        have : j1 * D = j2 * D := by omega
        exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < D) this
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        have hdm : q * D * (k / (q * D)) + k % (q * D) = k := Nat.div_add_mod k (q * D)
        rw [hk.2] at hdm
        set j0 := q * (k / (q * D)) + r
        have hkeq : c + j0 * D = k := by
          dsimp [j0]
          calc c + (q * (k / (q * D)) + r) * D = q * D * (k / (q * D)) + (c + r * D) := by ring
            _ = k := hdm
        refine ⟨j0, ?_, hkeq⟩
        have hj0_le : j0 ≤ m := by
          have : j0 * D ≤ m * D := by omega
          exact Nat.le_of_mul_le_mul_right this (by omega)
        simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        dsimp [j0]; rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr_lt]
      · intro j _; rfl
    rw [hsum_eq]
    have hphi_pos : (1 : ℝ) ≤ Nat.totient (q * D) := by
      exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos (by omega) (by omega))
    have hdiff_main : |(M_m : ℝ) / (Nat.totient (q * D) : ℝ) -
        ((D : ℝ) / (Nat.totient (q * D) : ℝ)) * ((m + 1 : ℕ) : ℝ)| ≤ (D : ℝ) := by
      have heq : (M_m : ℝ) / (Nat.totient (q * D) : ℝ) -
          ((D : ℝ) / (Nat.totient (q * D) : ℝ)) * ((m + 1 : ℕ) : ℝ) =
          ((c : ℝ) - (D : ℝ)) / (Nat.totient (q * D) : ℝ) := by
        dsimp [M_m]; push_cast; ring
      rw [heq, abs_div, abs_of_pos (by linarith : (0 : ℝ) < (Nat.totient (q * D) : ℝ))]
      have hcD_abs : |(c : ℝ) - (D : ℝ)| ≤ (D : ℝ) := by
        rw [abs_sub_le_iff]; constructor <;> linarith [(show (c : ℝ) < D by exact_mod_cast hcD)]
      exact (div_le_self (abs_nonneg _) hphi_pos).trans hcD_abs
    have herr_ap : |(∑ k ∈ (Finset.range (M_m + 1)).filter (fun k => k % (q * D) = c + r * D), KcSPC.w k) -
        (M_m : ℝ) / (Nat.totient (q * D) : ℝ)| ≤ Cg * s * (2 * L) ^ 2 + s * (2 * L) * L + 2 := by
      rcases Nat.lt_or_ge M_m 2 with hMm2 | hMm2
      · have hMm1 : M_m = 1 := by omega
        have hz : ∑ k ∈ (Finset.range (M_m + 1)).filter (fun k => k % (q * D) = c + r * D), KcSPC.w k = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hk1 : k ≤ 1 := by have := Finset.mem_range.mp (Finset.mem_filter.mp hk).1; omega
          have hnp : ¬ k.Prime := by interval_cases k <;> decide
          simp [KcSPC.w, hnp]
        rw [hz, zero_sub, abs_neg, abs_of_nonneg (by positivity), hMm1]
        have h1 : ((1 : ℕ) : ℝ) / (Nat.totient (q * D) : ℝ) ≤ 1 := by
          push_cast; exact div_le_self zero_le_one hphi_pos
        have hnn : 0 ≤ Cg * s * (2 * L) ^ 2 + s * (2 * L) * L := by positivity
        linarith
      · have hqD_pos_nat : 1 ≤ q * D := Nat.mul_pos hq1 (by omega)
        have h := KcSPC.major_ap_err Cg hGrh (q * D) (c + r * D) M_m hqD_pos_nat hr_lt_qD hr_cop_qD hMm2
        have hMmR : (2 : ℝ) ≤ M_m := by exact_mod_cast hMm2
        have hMmx : (M_m : ℝ) ≤ x := by exact_mod_cast hMm_le
        have hsm : Real.sqrt (M_m : ℝ) ≤ s := Real.sqrt_le_sqrt hMmx
        have hlm : Real.log (M_m : ℝ) ≤ L := Real.log_le_log (by linarith) hMmx
        have hlm0 : 0 ≤ Real.log (M_m : ℝ) := Real.log_nonneg (by linarith)
        have hl2 : Real.log (2 * ((q * D : ℕ) : ℝ) * (M_m : ℝ)) ≤ 2 * L :=
          (Real.log_le_log (by positivity) (by gcongr)).trans hlog_2qDx
        have hl20 : 0 ≤ Real.log (2 * ((q * D : ℕ) : ℝ) * (M_m : ℝ)) := by
          apply Real.log_nonneg
          have hqD1 : (1 : ℝ) ≤ (q * D : ℕ) := by exact_mod_cast hqD_pos_nat
          nlinarith only [hqD1, hMmR]
        have b1 : Cg * Real.sqrt (M_m : ℝ) * (Real.log (2 * ((q * D : ℕ) : ℝ) * (M_m : ℝ))) ^ 2 ≤
            Cg * s * (2 * L) ^ 2 := by gcongr
        have b2 : Real.sqrt (M_m : ℝ) * (2 * Real.log (M_m : ℝ)) * Real.log (M_m : ℝ) ≤
            s * (2 * L) * L := by gcongr
        linarith
    have htri := abs_add_le
      ((∑ k ∈ (Finset.range (M_m + 1)).filter (fun k => k % (q * D) = c + r * D), KcSPC.w k) -
        (M_m : ℝ) / (Nat.totient (q * D) : ℝ))
      ((M_m : ℝ) / (Nat.totient (q * D) : ℝ) -
        ((D : ℝ) / (Nat.totient (q * D) : ℝ)) * ((m + 1 : ℕ) : ℝ))
    have hadd_eq : ((∑ k ∈ (Finset.range (M_m + 1)).filter (fun k => k % (q * D) = c + r * D), KcSPC.w k) -
        (M_m : ℝ) / (Nat.totient (q * D) : ℝ)) +
      ((M_m : ℝ) / (Nat.totient (q * D) : ℝ) -
        ((D : ℝ) / (Nat.totient (q * D) : ℝ)) * ((m + 1 : ℕ) : ℝ)) =
      (∑ k ∈ (Finset.range (M_m + 1)).filter (fun k => k % (q * D) = c + r * D), KcSPC.w k) -
        ((D : ℝ) / (Nat.totient (q * D) : ℝ)) * ((m + 1 : ℕ) : ℝ) := by ring
    rw [hadd_eq] at htri
    dsimp [E_ap]; linarith
  have hnoncop_bd : ‖∑ r ∈ (Finset.range q).filter (fun r => ¬ Nat.Coprime (c + r * D) q),
      KcSPC.eF (((r * a : ℕ) : ℝ) / (q : ℝ)) *
        (∑ j ∈ Finset.range J, ((if j % q = r then KcSPC.w (c + j * D) else 0 : ℝ) : ℂ) * KcSPC.eF ((j : ℝ) * γ))‖ ≤
      Real.log ((q * D : ℕ) : ℝ) := by
    calc _ ≤ ∑ r ∈ (Finset.range q).filter (fun r => ¬ Nat.Coprime (c + r * D) q),
            ‖KcSPC.eF (((r * a : ℕ) : ℝ) / (q : ℝ)) *
              (∑ j ∈ Finset.range J, ((if j % q = r then KcSPC.w (c + j * D) else 0 : ℝ) : ℂ) * KcSPC.eF ((j : ℝ) * γ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ r ∈ (Finset.range q).filter (fun r => ¬ Nat.Coprime (c + r * D) q),
            ∑ j ∈ Finset.range J, (if j % q = r then KcSPC.w (c + j * D) else 0) := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [norm_mul, KcSPC.major_eF_norm, one_mul]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, KcSPC.major_eF_norm, mul_one]
          split_ifs
          · exact le_of_eq (abs_of_nonneg (KcSPC.sieve_w_nonneg _))
          · simp
      _ ≤ ∑ k ∈ (Finset.range (x + 1)).filter (fun k => ¬ Nat.Coprime (k % (q * D)) (q * D)), abelW k := by
          rw [Finset.sum_comm]
          have hinner_le : ∀ j ∈ Finset.range J,
              (∑ r ∈ (Finset.range q).filter (fun r => ¬ Nat.Coprime (c + r * D) q),
                if j % q = r then KcSPC.w (c + j * D) else 0) =
              if ¬ Nat.Coprime (c + (j % q) * D) q then KcSPC.w (c + j * D) else 0 := by
            intro j _
            by_cases hnc : ¬ Nat.Coprime (c + (j % q) * D) q
            · rw [if_pos hnc, Finset.sum_eq_single_of_mem (j % q)
                (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt j (by omega)), hnc⟩)]
              · simp
              · intro r _ hr; simp [Ne.symm hr]
            · rw [if_neg hnc]
              refine Finset.sum_eq_zero fun r hr => ?_
              have hne : j % q ≠ r := fun heq => (Finset.mem_filter.mp hr).2 (heq ▸ (not_not.mp hnc))
              simp [hne]
          rw [Finset.sum_congr rfl hinner_le, ← Finset.sum_filter]
          have hinj : Set.InjOn (fun j => c + j * D)
              ↑((Finset.range J).filter (fun j => ¬ Nat.Coprime (c + (j % q) * D) q)) := by
            intro j1 _ j2 _ heq
            have : j1 * D = j2 * D := Nat.add_left_cancel heq
            exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < D) this
          have himg : ((Finset.range J).filter (fun j => ¬ Nat.Coprime (c + (j % q) * D) q)).image
              (fun j => c + j * D) ⊆
              (Finset.range (x + 1)).filter (fun k => ¬ Nat.Coprime (k % (q * D)) (q * D)) := by
            intro k hk
            rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
            rcases Finset.mem_filter.mp hj with ⟨hj_lt, hnc⟩
            have hcond := (mem_range_J_AP_iff D c x j (by omega) hc1).mpr (Finset.mem_range.mp hj_lt)
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
            intro hcop_k
            apply hnc
            have hcop1 : Nat.Coprime (c + j * D) (q * D) := by
              rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec]
              exact hcop_k.gcd_eq_one
            have hcop2 : Nat.Coprime (c + j * D) q := Nat.Coprime.coprime_dvd_right (dvd_mul_right q D) hcop1
            have hmod : (c + (j % q) * D) % q = (c + j * D) % q := by
              rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
            rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod, ← Nat.gcd_rec, Nat.gcd_comm]
            exact hcop2.gcd_eq_one
          calc ∑ j ∈ (Finset.range J).filter (fun j => ¬ Nat.Coprime (c + (j % q) * D) q), KcSPC.w (c + j * D)
              = ∑ k ∈ ((Finset.range J).filter (fun j => ¬ Nat.Coprime (c + (j % q) * D) q)).image (fun j => c + j * D), abelW k := by
                rw [Finset.sum_image hinj]; rfl
            _ ≤ ∑ k ∈ (Finset.range (x + 1)).filter (fun k => ¬ Nat.Coprime (k % (q * D)) (q * D)), abelW k :=
                Finset.sum_le_sum_of_subset_of_nonneg himg (fun k _ _ => KcSPC.sieve_w_nonneg k)
      _ ≤ Real.log ((q * D : ℕ) : ℝ) :=
          (noncoprime_weight_aux_primes x (q * D) (Nat.mul_pos hq1 (by omega))).trans
            (noncoprime_weight_aux_log (q * D) (Nat.mul_pos hq1 (by omega)))
  have hP_approx : ‖(∑ j ∈ Finset.range J, (KcSPC.w (c + j * D) : ℂ) * KcSPC.eF ((j : ℝ) * ((a : ℝ) / (q : ℝ) + γ))) -
      (((D : ℝ) / (Nat.totient (q * D) : ℝ) : ℝ) : ℂ) * charSumAP D c q a * (KcSPC.eF (-γ) * KcSPC.Kf J γ)‖ ≤
      Real.log ((q * D : ℕ) : ℝ) + (q : ℝ) * E_ap * (1 + 2 * Real.pi * (J : ℝ) * |γ|) := by
    rw [hP_split, ← Finset.sum_filter_add_sum_filter_not (Finset.range q) (fun r => Nat.Coprime (c + r * D) q)]
    have hmain_eq : (((D : ℝ) / (Nat.totient (q * D) : ℝ) : ℝ) : ℂ) * charSumAP D c q a * (KcSPC.eF (-γ) * KcSPC.Kf J γ) =
        ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime (c + r * D) q),
          KcSPC.eF (((r * a : ℕ) : ℝ) / (q : ℝ)) *
            ((((D : ℝ) / (Nat.totient (q * D) : ℝ) : ℝ) : ℂ) * (KcSPC.eF (-γ) * KcSPC.Kf J γ)) := by
      unfold charSumAP; rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hmain_eq, add_sub_right_comm, ← Finset.sum_sub_distrib]
    refine (norm_add_le _ _).trans ?_
    have hcop_sum : ‖∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime (c + r * D) q),
        (KcSPC.eF (((r * a : ℕ) : ℝ) / (q : ℝ)) *
          (∑ j ∈ Finset.range J, ((if j % q = r then KcSPC.w (c + j * D) else 0 : ℝ) : ℂ) * KcSPC.eF ((j : ℝ) * γ)) -
         KcSPC.eF (((r * a : ℕ) : ℝ) / (q : ℝ)) *
          ((((D : ℝ) / (Nat.totient (q * D) : ℝ) : ℝ) : ℂ) * (KcSPC.eF (-γ) * KcSPC.Kf J γ)))‖ ≤
        (q : ℝ) * E_ap * (1 + 2 * Real.pi * (J : ℝ) * |γ|) := by
      calc _ ≤ ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime (c + r * D) q),
              ‖KcSPC.eF (((r * a : ℕ) : ℝ) / (q : ℝ)) *
                ((∑ j ∈ Finset.range J, ((if j % q = r then KcSPC.w (c + j * D) else 0 : ℝ) : ℂ) * KcSPC.eF ((j : ℝ) * γ)) -
                 (((D : ℝ) / (Nat.totient (q * D) : ℝ) : ℝ) : ℂ) * (KcSPC.eF (-γ) * KcSPC.Kf J γ))‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
            rw [← mul_sub]
        _ ≤ ∑ _r ∈ (Finset.range q).filter (fun r => Nat.Coprime (c + r * D) q),
              (E_ap * (1 + 2 * Real.pi * (J : ℝ) * |γ|)) := by
            refine Finset.sum_le_sum fun r hr => ?_
            rw [norm_mul, KcSPC.major_eF_norm, one_mul]
            exact hcop_r r hr
        _ = (((Finset.range q).filter (fun r => Nat.Coprime (c + r * D) q)).card : ℝ) *
              (E_ap * (1 + 2 * Real.pi * (J : ℝ) * |γ|)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (q : ℝ) * (E_ap * (1 + 2 * Real.pi * (J : ℝ) * |γ|)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range q)
        _ = (q : ℝ) * E_ap * (1 + 2 * Real.pi * (J : ℝ) * |γ|) := by ring
    linarith [hcop_sum, hnoncop_bd]
  have htot_err_bd : Real.log ((q * D : ℕ) : ℝ) + (q : ℝ) * E_ap * (1 + 2 * Real.pi * (J : ℝ) * |γ|) +
      KcSPC.kap D * (q : ℝ) ≤ (X : ℝ) / L ^ K_err := by
    have hlog_qD : Real.log ((q * D : ℕ) : ℝ) ≤ 2 * L := by
      have h1 : ((q * D : ℕ) : ℝ) ≤ 2 * ((q * D : ℕ) : ℝ) * (x : ℝ) := by
        have h1' : (1 : ℝ) ≤ 2 * (x : ℝ) := by linarith
        nlinarith only [h1', show (0 : ℝ) ≤ (q * D : ℕ) by positivity]
      exact (Real.log_le_log (by positivity) h1).trans hlog_2qDx
    have hkapD : KcSPC.kap D ≤ (D : ℝ) := by
      unfold KcSPC.kap
      exact div_le_self (Nat.cast_nonneg D) (by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < D))
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hJγ : 1 + 2 * Real.pi * (J : ℝ) * |γ| ≤ 14 * (Q : ℝ) := by
      have h1 : (J : ℝ) * |γ| ≤ 2 * (Q : ℝ) := by
        calc (J : ℝ) * |γ| ≤ (2 * (X : ℝ)) * |γ| := mul_le_mul_of_nonneg_right hJ_le_2X (abs_nonneg γ)
          _ = 2 * ((X : ℝ) * |γ|) := by ring
          _ ≤ 2 * (Q : ℝ) := by linarith [hXγ]
      have hJγ_nn : 0 ≤ (J : ℝ) * |γ| := by positivity
      nlinarith only [hpi, hQ1, h1, hJγ_nn]
    have hEap_le : E_ap ≤ s * ((4 * Cg + 6) * (2 : ℝ) ^ A_nat) * L ^ (A_nat + 2) := by
      have h2A : (1 : ℝ) ≤ (2 : ℝ) ^ A_nat := one_le_pow₀ (by norm_num)
      have hD_le_sL : (D : ℝ) ≤ (2 : ℝ) ^ A_nat * s * L ^ (A_nat + 2) := by
        have h1 : L ^ A_nat ≤ L ^ (A_nat + 2) := pow_le_pow_right₀ hL1 (by omega)
        have h2 : (D : ℝ) ≤ (2 : ℝ) ^ A_nat * L ^ (A_nat + 2) := hDL'.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
        have hnn2 : 0 ≤ (2 : ℝ) ^ A_nat * L ^ (A_nat + 2) := by positivity
        nlinarith only [hs1, h2, hnn2]
      have hL2_le : L ^ 2 ≤ L ^ (A_nat + 2) := pow_le_pow_right₀ hL1 (by omega)
      have h1_le : (1 : ℝ) ≤ s * L ^ (A_nat + 2) :=
        one_le_mul_of_one_le_of_one_le hs1 (one_le_pow₀ hL1)
      have hterm_main : (4 * Cg + 2) * (s * L ^ 2) ≤ (4 * Cg + 2) * (2 : ℝ) ^ A_nat * (s * L ^ (A_nat + 2)) := by
        have h1 : s * L ^ 2 ≤ s * L ^ (A_nat + 2) := mul_le_mul_of_nonneg_left hL2_le (by linarith)
        have h2 : s * L ^ (A_nat + 2) ≤ (2 : ℝ) ^ A_nat * (s * L ^ (A_nat + 2)) :=
          le_mul_of_one_le_left (by positivity) h2A
        nlinarith only [h1, h2, hCg]
      have h2_le : (2 : ℝ) ≤ 2 * (2 : ℝ) ^ A_nat * (s * L ^ (A_nat + 2)) := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ A_nat * (s * L ^ (A_nat + 2)) :=
          one_le_mul_of_one_le_of_one_le h2A h1_le
        linarith
      have hnn_all : 0 ≤ (2 : ℝ) ^ A_nat * (s * L ^ (A_nat + 2)) := by positivity
      dsimp [E_ap]
      linarith [hterm_main, hD_le_sL, h2_le, hnn_all]
    have hterm1 : Real.log ((q * D : ℕ) : ℝ) ≤ s * (2 * L ^ (2 * B0 + A_nat + 2)) := by
      have hL_pow : L ≤ L ^ (2 * B0 + A_nat + 2) := le_self_pow₀ hL1 (by omega)
      have hL_nn : 0 ≤ L ^ (2 * B0 + A_nat + 2) := by positivity
      nlinarith only [hs1, hlog_qD, hL_pow, hL_nn]
    have hterm2 : (q : ℝ) * E_ap * (1 + 2 * Real.pi * (J : ℝ) * |γ|) ≤
        s * (14 * (4 * Cg + 6) * (2 : ℝ) ^ A_nat * (4 : ℝ) ^ (2 * B0) * L ^ (2 * B0 + A_nat + 2)) := by
      have hqQ2 : (q : ℝ) * (Q : ℝ) ≤ (4 : ℝ) ^ (2 * B0) * L ^ (2 * B0) := by
        have h1 : (q : ℝ) * (Q : ℝ) ≤ (Q : ℝ) * (Q : ℝ) := mul_le_mul_of_nonneg_right hqQ_R (by positivity)
        have h2 : (Q : ℝ) * (Q : ℝ) ≤ ((4 : ℝ) ^ B0 * L ^ B0) * ((4 : ℝ) ^ B0 * L ^ B0) :=
          mul_le_mul hQ_le' hQ_le' (by positivity) (by positivity)
        have h3 : ((4 : ℝ) ^ B0 * L ^ B0) * ((4 : ℝ) ^ B0 * L ^ B0) = (4 : ℝ) ^ (2 * B0) * L ^ (2 * B0) := by
          rw [show 2 * B0 = B0 + B0 by omega, pow_add, pow_add]; ring
        linarith
      calc (q : ℝ) * E_ap * (1 + 2 * Real.pi * (J : ℝ) * |γ|)
          ≤ (q : ℝ) * (s * ((4 * Cg + 6) * (2 : ℝ) ^ A_nat) * L ^ (A_nat + 2)) * (14 * (Q : ℝ)) := by
            have h1 := mul_le_mul_of_nonneg_left hEap_le hqpos.le
            exact mul_le_mul h1 hJγ (by positivity) (by positivity)
        _ = s * (14 * (4 * Cg + 6) * (2 : ℝ) ^ A_nat * ((q : ℝ) * (Q : ℝ)) * L ^ (A_nat + 2)) := by ring
        _ ≤ s * (14 * (4 * Cg + 6) * (2 : ℝ) ^ A_nat * ((4 : ℝ) ^ (2 * B0) * L ^ (2 * B0)) * L ^ (A_nat + 2)) := by
            gcongr
        _ = s * (14 * (4 * Cg + 6) * (2 : ℝ) ^ A_nat * (4 : ℝ) ^ (2 * B0) * L ^ (2 * B0 + A_nat + 2)) := by
            rw [show 2 * B0 + A_nat + 2 = 2 * B0 + (A_nat + 2) by omega, pow_add]; ring
    have hterm3 : KcSPC.kap D * (q : ℝ) ≤ s * ((2 : ℝ) ^ A_nat * (4 : ℝ) ^ (2 * B0) * L ^ (2 * B0 + A_nat + 2)) := by
      have h1 : KcSPC.kap D * (q : ℝ) ≤ ((2 : ℝ) ^ A_nat * L ^ A_nat) * ((4 : ℝ) ^ B0 * L ^ B0) :=
        mul_le_mul (hkapD.trans hDL') (hqQ_R.trans hQ_le') hqpos.le (by positivity)
      have h2 : (4 : ℝ) ^ B0 ≤ (4 : ℝ) ^ (2 * B0) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 : L ^ (A_nat + B0) ≤ L ^ (2 * B0 + A_nat + 2) := pow_le_pow_right₀ hL1 (by omega)
      have h4 : ((2 : ℝ) ^ A_nat * L ^ A_nat) * ((4 : ℝ) ^ B0 * L ^ B0) =
          (2 : ℝ) ^ A_nat * (4 : ℝ) ^ B0 * L ^ (A_nat + B0) := by rw [pow_add]; ring
      have h5 : (2 : ℝ) ^ A_nat * (4 : ℝ) ^ B0 * L ^ (A_nat + B0) ≤
          (2 : ℝ) ^ A_nat * (4 : ℝ) ^ (2 * B0) * L ^ (2 * B0 + A_nat + 2) := by gcongr
      have hnn5 : 0 ≤ (2 : ℝ) ^ A_nat * (4 : ℝ) ^ (2 * B0) * L ^ (2 * B0 + A_nat + 2) := by positivity
      nlinarith only [hs1, h1, h4, h5, hnn5]
    have hsum_s : Real.log ((q * D : ℕ) : ℝ) + (q : ℝ) * E_ap * (1 + 2 * Real.pi * (J : ℝ) * |γ|) +
        KcSPC.kap D * (q : ℝ) ≤ s * ((Kbig / (2 * (2 : ℝ) ^ A_nat)) * L ^ (2 * B0 + A_nat + 2)) := by
      have hK4 : 2 + 14 * (4 * Cg + 6) * (2 : ℝ) ^ A_nat * (4 : ℝ) ^ (2 * B0) +
          (2 : ℝ) ^ A_nat * (4 : ℝ) ^ (2 * B0) ≤ Kbig / (2 * (2 : ℝ) ^ A_nat) := by
        dsimp [Kbig]
        have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ A_nat := by positivity
        have h2pow1 : (1 : ℝ) ≤ (2 : ℝ) ^ A_nat := one_le_pow₀ (by norm_num)
        have h4pow1 : (1 : ℝ) ≤ (4 : ℝ) ^ (2 * B0) := one_le_pow₀ (by norm_num)
        have h2sq : (2 : ℝ) ^ (2 * A_nat) = (2 : ℝ) ^ A_nat * (2 : ℝ) ^ A_nat := by
          rw [show 2 * A_nat = A_nat + A_nat by omega, pow_add]
        rw [h2sq]
        have hsimp : 200 * (Cg + 10) * ((2 : ℝ) ^ A_nat * (2 : ℝ) ^ A_nat) * (4 : ℝ) ^ (2 * B0) /
            (2 * (2 : ℝ) ^ A_nat) = 100 * (Cg + 10) * (2 : ℝ) ^ A_nat * (4 : ℝ) ^ (2 * B0) := by
          field_simp [h2pow_pos.ne']; ring
        rw [hsimp]
        have h24 : (1 : ℝ) ≤ (2 : ℝ) ^ A_nat * (4 : ℝ) ^ (2 * B0) :=
          one_le_mul_of_one_le_of_one_le h2pow1 h4pow1
        nlinarith only [hCg, h24]
      have hnn : 0 ≤ s * L ^ (2 * B0 + A_nat + 2) := by positivity
      calc _ ≤ s * (2 * L ^ (2 * B0 + A_nat + 2)) +
              s * (14 * (4 * Cg + 6) * (2 : ℝ) ^ A_nat * (4 : ℝ) ^ (2 * B0) * L ^ (2 * B0 + A_nat + 2)) +
              s * ((2 : ℝ) ^ A_nat * (4 : ℝ) ^ (2 * B0) * L ^ (2 * B0 + A_nat + 2)) := by linarith [hterm1, hterm2, hterm3]
        _ = (2 + 14 * (4 * Cg + 6) * (2 : ℝ) ^ A_nat * (4 : ℝ) ^ (2 * B0) +
              (2 : ℝ) ^ A_nat * (4 : ℝ) ^ (2 * B0)) * (s * L ^ (2 * B0 + A_nat + 2)) := by ring
        _ ≤ (Kbig / (2 * (2 : ℝ) ^ A_nat)) * (s * L ^ (2 * B0 + A_nat + 2)) := mul_le_mul_of_nonneg_right hK4 hnn
        _ = s * ((Kbig / (2 * (2 : ℝ) ^ A_nat)) * L ^ (2 * B0 + A_nat + 2)) := by ring
    refine hsum_s.trans ?_
    rw [le_div_iff₀ (by positivity)]
    have hmul_le : s * ((Kbig / (2 * (2 : ℝ) ^ A_nat)) * L ^ (2 * B0 + A_nat + 2)) * L ^ K_err * (2 * (D : ℝ)) ≤ (x : ℝ) := by
      have hpow : L ^ (2 * B0 + A_nat + 2) * L ^ K_err * L ^ A_nat ≤ L ^ Ptot := by
        rw [← pow_add, ← pow_add]
        exact pow_le_pow_right₀ hL1 (by dsimp [Ptot]; omega)
      have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ A_nat := by positivity
      calc s * ((Kbig / (2 * (2 : ℝ) ^ A_nat)) * L ^ (2 * B0 + A_nat + 2)) * L ^ K_err * (2 * (D : ℝ))
          ≤ s * ((Kbig / (2 * (2 : ℝ) ^ A_nat)) * L ^ (2 * B0 + A_nat + 2)) * L ^ K_err *
              (2 * ((2 : ℝ) ^ A_nat * L ^ A_nat)) := by gcongr
        _ = s * (Kbig * (L ^ (2 * B0 + A_nat + 2) * L ^ K_err * L ^ A_nat)) := by
            field_simp [h2pow_pos.ne']
        _ ≤ s * (Kbig * L ^ Ptot) := by gcongr
        _ ≤ s * s := mul_le_mul_of_nonneg_left hK_bd (by positivity)
        _ = (x : ℝ) := hss
    have h2D_pos : (0 : ℝ) < 2 * (D : ℝ) := by positivity
    nlinarith only [hmul_le, hx_le_2DX, h2D_pos]
  rw [expo_gAP_split D c x X (by omega) hc1 le_rfl ((a : ℝ) / (q : ℝ) + γ)]
  by_cases hq_eq1 : q = 1
  · subst hq_eq1
    have hm0 : mcoefAP D c 1 a = 0 := by simp [mcoefAP]
    rw [hm0, zero_mul, sub_zero]
    have hchar1 : charSumAP D c 1 a = 1 := by
      unfold charSumAP; simp [KcSPC.eF]
    have ha_int : KcSPC.eF (-((a : ℝ) / ((1 : ℕ) : ℝ) + γ)) * KcSPC.Kf J ((a : ℝ) / ((1 : ℕ) : ℝ) + γ) =
        KcSPC.eF (-γ) * KcSPC.Kf J γ := by
      rw [← sum_range_eF_eq, ← sum_range_eF_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.cast_one, div_one, mul_add, add_comm ((j : ℝ) * (a : ℝ)),
        show (j : ℝ) * (a : ℝ) = (((j * a : ℕ) : ℤ) : ℝ) by push_cast; ring, KcSPC.major_eF_add_int]
    change ‖(∑ j ∈ Finset.range J, (KcSPC.w (c + j * D) : ℂ) * KcSPC.eF ((j : ℝ) * ((a : ℝ) / ((1 : ℕ) : ℝ) + γ))) -
        (KcSPC.kap D : ℂ) * (KcSPC.eF (-((a : ℝ) / ((1 : ℕ) : ℝ) + γ)) * KcSPC.Kf J ((a : ℝ) / ((1 : ℕ) : ℝ) + γ))‖ ≤ _
    rw [ha_int]
    rw [one_mul, hchar1, mul_one] at hP_approx
    rw [one_mul] at htot_err_bd
    have hkap_eq : (((D : ℝ) / (Nat.totient D : ℝ) : ℝ) : ℂ) = (KcSPC.kap D : ℂ) := rfl
    rw [hkap_eq] at hP_approx
    have hkap_nn : 0 ≤ KcSPC.kap D * ((1 : ℕ) : ℝ) := by unfold KcSPC.kap; positivity
    exact (hP_approx.trans (le_add_of_nonneg_right hkap_nn)).trans htot_err_bd
  · have hq2 : 2 ≤ q := by omega
    have hM_bd : ‖(KcSPC.kap D : ℂ) * (KcSPC.eF (-((a : ℝ) / (q : ℝ) + γ)) * KcSPC.Kf J ((a : ℝ) / (q : ℝ) + γ))‖ ≤
        KcSPC.kap D * (q : ℝ) := by
      have hkap0 : 0 ≤ KcSPC.kap D := by unfold KcSPC.kap; positivity
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hkap0,
        KcSPC.major_eF_norm, one_mul]
      refine mul_le_mul_of_nonneg_left ?_ hkap0
      rw [KcSPC.major_Kf_range]
      have hγ_le : |γ| ≤ 1 / (2 * (q : ℝ)) := by
        refine hγ.trans ?_
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [hX_ge_2Q, hqpos]
      have hfar : ∀ k : ℤ, 1 / (2 * (q : ℝ)) ≤ |((a : ℝ) / (q : ℝ) + γ) - (k : ℝ)| := by
        have h := KcSPC.major_far 1 q a hq1 ha (by intro hd; have := Nat.le_of_dvd one_pos hd; omega) γ (by simpa using hγ_le)
        simpa using h
      have hgeom := KcSPC.major_geom ((a : ℝ) / (q : ℝ) + γ) (1 / (2 * (q : ℝ))) (by positivity) hfar J
      rw [show (1 : ℝ) / (2 * (1 / (2 * (q : ℝ)))) = (q : ℝ) by field_simp [hqpos.ne']] at hgeom
      exact hgeom
    have hm_match : (((D : ℝ) / (Nat.totient (q * D) : ℝ) : ℝ) : ℂ) * charSumAP D c q a = mcoefAP D c q a := by
      unfold mcoefAP
      by_cases hcop : Nat.Coprime q D
      · rw [if_neg (by tauto), Nat.totient_mul hcop]
        unfold KcSPC.kap
        push_cast
        have hphiq : (Nat.totient q : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq1).ne'
        have hphiD : (Nat.totient D : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < D)).ne'
        field_simp [hphiq, hphiD]
      · rw [if_pos (Or.inr hcop), charSumAP_eq_zero_of_not_coprime D c q a hq1 ha hcop, mul_zero]
    rw [hm_match] at hP_approx
    have hsplit_eq : (∑ j ∈ Finset.range J, (KcSPC.w (c + j * D) : ℂ) * KcSPC.eF ((j : ℝ) * ((a : ℝ) / (q : ℝ) + γ))) -
        (KcSPC.kap D : ℂ) * (KcSPC.eF (-((a : ℝ) / (q : ℝ) + γ)) * KcSPC.Kf J ((a : ℝ) / (q : ℝ) + γ)) -
        mcoefAP D c q a * (KcSPC.eF (-γ) * KcSPC.Kf J γ) =
        ((∑ j ∈ Finset.range J, (KcSPC.w (c + j * D) : ℂ) * KcSPC.eF ((j : ℝ) * ((a : ℝ) / (q : ℝ) + γ))) -
          mcoefAP D c q a * (KcSPC.eF (-γ) * KcSPC.Kf J γ)) -
        (KcSPC.kap D : ℂ) * (KcSPC.eF (-((a : ℝ) / (q : ℝ) + γ)) * KcSPC.Kf J ((a : ℝ) / (q : ℝ) + γ)) := by ring
    rw [hsplit_eq]
    refine (norm_sub_le _ _).trans ?_
    linarith [hP_approx, hM_bd, htot_err_bd]

/-! ### Part 7: Major-arc integral, Circle-method fourth moment, and Energy bound for `gAP` -/

lemma major_integral_gAP (A_nat : ℕ) (hA : 1 ≤ A_nat) :
    ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℕ, 16 ≤ X0 ∧ ∀ x : ℕ, X0 ≤ x →
      ∀ D c y : ℕ, 2 ≤ D → 2 ≤ y → primorial y ∣ D → (D : ℝ) ≤ (2 * Real.log (x : ℝ)) ^ A_nat →
      1 ≤ c → c < D →
      ∑ q ∈ Finset.Icc 1 (Q_AP A_nat x),
        ∑ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
          ∫ γ in (-((Q_AP A_nat x : ℝ) / ((q : ℝ) * ((x / D : ℕ) : ℝ))))..
              ((Q_AP A_nat x : ℝ) / ((q : ℝ) * ((x / D : ℕ) : ℝ))),
            ‖mcoefAP D c q a * (KcSPC.eF (-γ) * KcSPC.Kf (J_AP D c x) γ)‖ ^ 4 ≤
        C * (KcSPC.kap D) ^ 4 * ((x / D : ℕ) : ℝ) ^ 3 / (y : ℝ) ^ 2 := by
  obtain ⟨Cnt, hCnt, hnt⟩ := KcSPC.majint_nt
  set B0 := B0N A_nat
  have hev := ev_polylog_le_sqrt (4 * (2 : ℝ) ^ A_nat * (4 : ℝ) ^ B0) (A_nat + B0 + 4)
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.mp (hev.and (Filter.eventually_ge_atTop (16 : ℝ)))
  refine ⟨8 * Cnt, by positivity, max (Nat.ceil X1) 16, le_max_right _ _, ?_⟩
  intro x hx D c y hD2 hy2 hpyD hDL hc1 hcD
  have hx16 : 16 ≤ x := le_trans (le_max_right _ _) hx
  have hxX1 : X1 ≤ (x : ℝ) := (Nat.le_ceil X1).trans (by exact_mod_cast le_trans (le_max_left _ _) hx)
  obtain ⟨h8_bd, hx16R⟩ := hX1 (x : ℝ) hxX1
  set Q := Q_AP A_nat x
  set X := x / D
  set J := J_AP D c x
  have hx0 : (0 : ℝ) < x := by linarith
  have hL1 : 1 ≤ Real.log (x : ℝ) := by
    rw [Real.le_log_iff_exp_le hx0]; linarith [Real.exp_one_lt_d9]
  have hDL' : (D : ℝ) ≤ (2 : ℝ) ^ A_nat * (Real.log (x : ℝ)) ^ A_nat := by rwa [mul_pow] at hDL
  have hQ_le : (Q : ℝ) ≤ (4 * Real.log (x : ℝ)) ^ B0 := Q_AP_le_pow A_nat x hx16
  have h4DQ_le_x : 4 * (D : ℝ) * (Q : ℝ) ≤ (x : ℝ) := by
    have h1 : 4 * (D : ℝ) * (Q : ℝ) ≤ 4 * (2 : ℝ) ^ A_nat * (4 : ℝ) ^ B0 * (Real.log (x : ℝ)) ^ (A_nat + B0) := by
      calc 4 * (D : ℝ) * (Q : ℝ)
          ≤ 4 * ((2 : ℝ) ^ A_nat * (Real.log (x : ℝ)) ^ A_nat) * (4 * Real.log (x : ℝ)) ^ B0 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hDL' (by norm_num)) hQ_le (Nat.cast_nonneg Q) (by positivity)
        _ = 4 * (2 : ℝ) ^ A_nat * (4 : ℝ) ^ B0 * (Real.log (x : ℝ)) ^ (A_nat + B0) := by rw [mul_pow, pow_add]; ring
    have hpow : (Real.log (x : ℝ)) ^ (A_nat + B0) ≤ (Real.log (x : ℝ)) ^ (A_nat + B0 + 4) :=
      pow_le_pow_right₀ hL1 (by omega)
    have hs : Real.sqrt (x : ℝ) ≤ (x : ℝ) := by
      have hss := Real.mul_self_sqrt hx0.le
      have hs1 : 1 ≤ Real.sqrt (x : ℝ) := by rw [Real.le_sqrt (by norm_num) hx0.le]; linarith
      nlinarith
    exact h1.trans ((mul_le_mul_of_nonneg_left hpow (by positivity)).trans (h8_bd.trans hs))
  have hQ1 : (1 : ℝ) ≤ Q := by
    have hL2 : 2 ≤ Nat.log 2 (x + 2) := (KcSPC.minor_L x (by omega)).1
    dsimp [Q, Q_AP]; exact_mod_cast Nat.one_le_pow B0 _ (by omega)
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hX_ge_2Q : 2 * (Q : ℝ) ≤ (X : ℝ) := by
    have hx_lt : (x : ℝ) < ((X : ℝ) + 1) * (D : ℝ) := by
      have : x < (x / D + 1) * D := by have := Nat.lt_div_mul_add (a := x) (by omega : 0 < D); nlinarith
      exact_mod_cast this
    nlinarith
  have hX1_pos : (1 : ℝ) ≤ X := by linarith
  have hJ3 : (J : ℝ) ^ 3 ≤ 8 * (X : ℝ) ^ 3 := by
    have hJ2X : (J : ℝ) ≤ 2 * (X : ℝ) := by
      have h1 : (J : ℝ) ≤ (X : ℝ) + 1 := by exact_mod_cast J_AP_le_div_add_one D c x
      linarith
    have := pow_le_pow_left₀ (Nat.cast_nonneg J) hJ2X 3
    linarith
  have hterm : ∀ q ∈ Finset.Icc 1 Q,
      ∑ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
        ∫ γ in (-((Q : ℝ) / ((q : ℝ) * (X : ℝ))))..((Q : ℝ) / ((q : ℝ) * (X : ℝ))),
          ‖mcoefAP D c q a * (KcSPC.eF (-γ) * KcSPC.Kf J γ)‖ ^ 4 ≤
      8 * (KcSPC.kap D) ^ 4 * (X : ℝ) ^ 3 *
        (if q ∣ primorial y ∨ ¬ Squarefree q then (0 : ℝ) else 1 / (Nat.totient q : ℝ) ^ 3) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    by_cases hbad : q = 1 ∨ ¬ Nat.Coprime q D ∨ ¬ Squarefree q
    · have h0 : ∀ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
          ∫ γ in (-((Q : ℝ) / ((q : ℝ) * (X : ℝ))))..((Q : ℝ) / ((q : ℝ) * (X : ℝ))),
            ‖mcoefAP D c q a * (KcSPC.eF (-γ) * KcSPC.Kf J γ)‖ ^ 4 = 0 := by
        intro a ha
        have hcop_a : Nat.Coprime a q := (Finset.mem_filter.mp ha).2
        have hnm := norm_mcoefAP D c q a hq1 hcop_a
        rw [if_pos hbad] at hnm
        have hm0 : mcoefAP D c q a = 0 := norm_eq_zero.mp hnm
        simp [hm0]
      rw [Finset.sum_eq_zero h0]
      have hkap0 : 0 ≤ KcSPC.kap D := by unfold KcSPC.kap; positivity
      split_ifs <;> positivity
    · push_neg at hbad
      rcases hbad with ⟨hqne1, hcopD, hsq⟩
      have hq2 : 2 ≤ q := by omega
      have hndvd : ¬ q ∣ primorial y := by
        intro hqpy
        have hqD : q ∣ D := hqpy.trans hpyD
        have hgcd : q ∣ Nat.gcd q D := Nat.dvd_gcd dvd_rfl hqD
        rw [hcopD.gcd_eq_one] at hgcd
        have := Nat.le_of_dvd one_pos hgcd
        omega
      rw [if_neg (by tauto)]
      set δ := (Q : ℝ) / ((q : ℝ) * (X : ℝ))
      have hδ0 : 0 ≤ δ := by positivity
      have hδ1 : δ ≤ 1 / 2 := by
        have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq2
        rw [div_le_iff₀ (by positivity)]
        nlinarith [hX_ge_2Q]
      have hint : ∀ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
          ∫ γ in (-δ)..δ, ‖mcoefAP D c q a * (KcSPC.eF (-γ) * KcSPC.Kf J γ)‖ ^ 4 ≤
            (KcSPC.kap D / (Nat.totient q : ℝ)) ^ 4 * (J : ℝ) ^ 3 := by
        intro a ha
        have hcop_a : Nat.Coprime a q := (Finset.mem_filter.mp ha).2
        have hnm := norm_mcoefAP D c q a hq1 hcop_a
        rw [if_neg (by tauto)] at hnm
        have heq : ∀ γ : ℝ, ‖mcoefAP D c q a * (KcSPC.eF (-γ) * KcSPC.Kf J γ)‖ ^ 4 =
            (KcSPC.kap D / (Nat.totient q : ℝ)) ^ 4 * ‖KcSPC.Kf J γ‖ ^ 4 := by
          intro γ
          rw [norm_mul, norm_mul, KcSPC.major_eF_norm, one_mul, hnm, mul_pow]
        simp_rw [heq, intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (KcSPC.majint_Kf_arc J δ hδ0 hδ1) (by positivity)
      have hphi_pos : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr (by omega)
      calc _ ≤ ∑ _a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
              ((KcSPC.kap D / (Nat.totient q : ℝ)) ^ 4 * (J : ℝ) ^ 3) := Finset.sum_le_sum hint
        _ = (((Finset.range (q + 1)).filter (fun a => Nat.Coprime a q)).card : ℝ) *
              ((KcSPC.kap D / (Nat.totient q : ℝ)) ^ 4 * (J : ℝ) ^ 3) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Nat.totient q : ℝ) * ((KcSPC.kap D / (Nat.totient q : ℝ)) ^ 4 * (J : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast KcSPC.majint_card q hq2) (by positivity)
        _ = (KcSPC.kap D) ^ 4 * (J : ℝ) ^ 3 * (1 / (Nat.totient q : ℝ) ^ 3) := by field_simp [hphi_pos.ne']
        _ ≤ (KcSPC.kap D) ^ 4 * (8 * (X : ℝ) ^ 3) * (1 / (Nat.totient q : ℝ) ^ 3) := by
            have hkap0 : 0 ≤ KcSPC.kap D := by unfold KcSPC.kap; positivity
            gcongr
        _ = 8 * (KcSPC.kap D) ^ 4 * (X : ℝ) ^ 3 * (1 / (Nat.totient q : ℝ) ^ 3) := by ring
  calc _ ≤ ∑ q ∈ Finset.Icc 1 Q,
          (8 * (KcSPC.kap D) ^ 4 * (X : ℝ) ^ 3 *
            (if q ∣ primorial y ∨ ¬ Squarefree q then (0 : ℝ) else 1 / (Nat.totient q : ℝ) ^ 3)) :=
        Finset.sum_le_sum hterm
    _ = 8 * (KcSPC.kap D) ^ 4 * (X : ℝ) ^ 3 *
          ∑ q ∈ Finset.Icc 1 Q,
            (if q ∣ primorial y ∨ ¬ Squarefree q then (0 : ℝ) else 1 / (Nat.totient q : ℝ) ^ 3) := by
        rw [← Finset.mul_sum]
    _ ≤ 8 * (KcSPC.kap D) ^ 4 * (X : ℝ) ^ 3 * (Cnt / (y : ℝ) ^ 2) := by
        have hkap0 : 0 ≤ KcSPC.kap D := by unfold KcSPC.kap; positivity
        exact mul_le_mul_of_nonneg_left (hnt y hy2 Q) (by positivity)
    _ = 8 * Cnt * (KcSPC.kap D) ^ 4 * (X : ℝ) ^ 3 / (y : ℝ) ^ 2 := by ring

set_option maxHeartbeats 800000 in
/-- Fourth-moment bound for `expo (x / D) (gAP D c x)` on the circle `[0, 1]`. -/
lemma circle_prefix_gAP (A_nat : ℕ) (hA : 1 ≤ A_nat) :
    ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℕ, 16 ≤ X0 ∧ ∀ x : ℕ, X0 ≤ x →
      ∀ D c y : ℕ, 2 ≤ D → 2 ≤ y → primorial y ∣ D → (D : ℝ) ≤ (2 * Real.log (x : ℝ)) ^ A_nat →
      1 ≤ c → c < D → Nat.Coprime c D →
      ∫ β in (0 : ℝ)..1, ‖KcSPC.expo (x / D) (gAP D c x) β‖ ^ 4 ≤
        C * (KcSPC.kap D) ^ 4 * ((x / D : ℕ) : ℝ) ^ 3 / (y : ℝ) ^ 2 := by
  set B0 := B0N A_nat
  set K_err := 4 * B0 + 4 * A_nat + 20
  obtain ⟨X1, hX1_16, hmin⟩ := minor_sup_gAP A_nat hA
  obtain ⟨X2, hX2_16, hmaj⟩ := major_approx_gAP A_nat K_err hA
  obtain ⟨Cm, hCm, X3, hX3_16, hmint⟩ := major_integral_gAP A_nat hA
  have hev_log : ∀ᶠ x : ℝ in Filter.atTop,
      (32 * (2 : ℝ) ^ (2 * A_nat) * (4 : ℝ) ^ (3 * B0)) ≤ (Real.log x) ^ (4 * K_err - 3 * B0 - 2 * A_nat) ∧
      (72 * (2 : ℝ) ^ (6 * A_nat)) ≤ (Real.log x) ^ 28 ∧
      4 * (2 : ℝ) ^ A_nat * (4 : ℝ) ^ B0 * (Real.log x) ^ (A_nat + B0 + 4) ≤ Real.sqrt x := by
    have hlog_inf : Filter.Tendsto Real.log Filter.atTop Filter.atTop := Real.tendsto_log_atTop
    have h1 : ∀ᶠ x : ℝ in Filter.atTop,
        max (32 * (2 : ℝ) ^ (2 * A_nat) * (4 : ℝ) ^ (3 * B0)) (72 * (2 : ℝ) ^ (6 * A_nat)) ≤ Real.log x :=
      hlog_inf.eventually (Filter.eventually_ge_atTop _)
    filter_upwards [h1, ev_polylog_le_sqrt (4 * (2 : ℝ) ^ A_nat * (4 : ℝ) ^ B0) (A_nat + B0 + 4),
      Filter.eventually_ge_atTop (16 : ℝ)] with x hx1 hx2 hx16
    have hL1 : 1 ≤ Real.log x := by
      rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
    have hp1 : Real.log x ≤ (Real.log x) ^ (4 * K_err - 3 * B0 - 2 * A_nat) :=
      le_self_pow₀ hL1 (by dsimp [K_err]; omega)
    have hp2 : Real.log x ≤ (Real.log x) ^ 28 := le_self_pow₀ hL1 (by norm_num)
    exact ⟨(le_max_left _ _).trans (hx1.trans hp1), (le_max_right _ _).trans (hx1.trans hp2), hx2⟩
  obtain ⟨X4_r, hX4⟩ := Filter.eventually_atTop.mp hev_log
  refine ⟨8 * Cm + 2, by positivity, max (max X1 X2) (max X3 (max (Nat.ceil X4_r) 16)),
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)), ?_⟩
  intro x hx D c y hD2 hy2 hpyD hDL hc1 hcD hc_cop
  have hx1 : X1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : X2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : X3 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx4 : X4_r ≤ (x : ℝ) := (Nat.le_ceil X4_r).trans
    (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx)
  have hx16 : 16 ≤ x := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx
  obtain ⟨hlog_big, hlog_min, h8_bd⟩ := hX4 (x : ℝ) hx4
  set X := x / D
  set Q := Q_AP A_nat x
  set L := Real.log (x : ℝ)
  set F : ℝ → ℂ := KcSPC.expo X (gAP D c x)
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hL1 : 1 ≤ L := by
    have hx16R : (16 : ℝ) ≤ x := by exact_mod_cast hx16
    rw [Real.le_log_iff_exp_le hx0]; linarith [Real.exp_one_lt_d9]
  have hDL' : (D : ℝ) ≤ (2 : ℝ) ^ A_nat * L ^ A_nat := by rwa [mul_pow] at hDL
  have hy_le_D : (y : ℝ) ≤ (D : ℝ) := by
    have h1 : y ≤ primorial y := KcSPC.circle_primorial_ge y hy2
    have h2 : primorial y ≤ D := Nat.le_of_dvd (by omega) hpyD
    exact_mod_cast le_trans h1 h2
  have hy_pos : (0 : ℝ) < y := by exact_mod_cast (show 0 < y by omega)
  have hy2_le : (y : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * A_nat) * L ^ (2 * A_nat) := by
    have h1 : (y : ℝ) ≤ (2 : ℝ) ^ A_nat * L ^ A_nat := hy_le_D.trans hDL'
    have h2 := pow_le_pow_left₀ hy_pos.le h1 2
    rw [mul_pow, ← pow_mul, ← pow_mul] at h2
    simpa [mul_comm] using h2
  have hkap_ge1 : (1 : ℝ) ≤ KcSPC.kap D := by
    unfold KcSPC.kap
    have hphi_pos : (0 : ℝ) < Nat.totient D := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < D)
    have hphi_le : (Nat.totient D : ℝ) ≤ D := by exact_mod_cast Nat.totient_le D
    exact (one_le_div hphi_pos).mpr hphi_le
  have hkap4_ge1 : (1 : ℝ) ≤ (KcSPC.kap D) ^ 4 := one_le_pow₀ hkap_ge1
  have hQ_le : (Q : ℝ) ≤ (4 * L) ^ B0 := Q_AP_le_pow A_nat x hx16
  have hQ1 : (1 : ℝ) ≤ Q := by
    have hL2n : 2 ≤ Nat.log 2 (x + 2) := (KcSPC.minor_L x (by omega)).1
    dsimp [Q, Q_AP]; exact_mod_cast Nat.one_le_pow B0 _ (by omega)
  have hX1_pos : (1 : ℝ) ≤ X := by
    have h4DQ : 4 * (D : ℝ) * (Q : ℝ) ≤ (x : ℝ) := by
      have h1 : 4 * (D : ℝ) * (Q : ℝ) ≤ 4 * (2 : ℝ) ^ A_nat * (4 : ℝ) ^ B0 * L ^ (A_nat + B0) := by
        calc 4 * (D : ℝ) * (Q : ℝ)
            ≤ 4 * ((2 : ℝ) ^ A_nat * L ^ A_nat) * (4 * L) ^ B0 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hDL' (by norm_num)) hQ_le (Nat.cast_nonneg Q) (by positivity)
          _ = 4 * (2 : ℝ) ^ A_nat * (4 : ℝ) ^ B0 * L ^ (A_nat + B0) := by rw [mul_pow, pow_add]; ring
      have hpow : L ^ (A_nat + B0) ≤ L ^ (A_nat + B0 + 4) := pow_le_pow_right₀ hL1 (by omega)
      have hs : Real.sqrt (x : ℝ) ≤ (x : ℝ) := by
        have hss := Real.mul_self_sqrt hx0.le
        have hx16R : (16 : ℝ) ≤ x := by exact_mod_cast hx16
        have hs1 : 1 ≤ Real.sqrt (x : ℝ) := by rw [Real.le_sqrt (by norm_num) hx0.le]; linarith
        nlinarith only [hss, hs1]
      exact h1.trans ((mul_le_mul_of_nonneg_left hpow (by positivity)).trans (h8_bd.trans hs))
    have hx_lt : (x : ℝ) < ((X : ℝ) + 1) * (D : ℝ) := by
      have : x < (x / D + 1) * D := by
        have := Nat.lt_div_mul_add (a := x) (by omega : 0 < D); rw [add_mul, one_mul]; omega
      exact_mod_cast this
    have hDpos : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
    nlinarith only [h4DQ, hx_lt, hDpos, hQ1]
  have hXpos : (0 : ℝ) < X := by linarith
  have hFc : Continuous F := by unfold F KcSPC.expo KcSPC.eF; fun_prop
  set M : ℝ := (3 * (2 : ℝ) ^ A_nat) * (X : ℝ) / L ^ (3 * A_nat + 14)
  have hsplit := KcSPC.arc_split F hFc Q (fun q => (Q : ℝ) / ((q : ℝ) * (X : ℝ)))
    (fun q => by positivity) M (by positivity)
    (fun β hβ hn => hmin x hx1 D c hD2 hDL hc1 hcD β hβ hn)
  have hminorT : M ^ 2 * (∫ β in (0 : ℝ)..1, ‖F β‖ ^ 2) ≤ (KcSPC.kap D) ^ 4 * (X : ℝ) ^ 3 / (y : ℝ) ^ 2 := by
    rw [KcSPC.parseval X (gAP D c x)]
    have hL2_bd : ∑ j ∈ Finset.range (X + 1), (gAP D c x j) ^ 2 ≤
        8 * (2 : ℝ) ^ (2 * A_nat) * (X : ℝ) * L ^ (2 * A_nat) := by
      have hterm : ∀ j ∈ Finset.range (X + 1), (gAP D c x j) ^ 2 ≤ (2 * (2 : ℝ) ^ A_nat * L ^ A_nat) ^ 2 := by
        intro j _
        rw [← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        have habs := gAP_abs_le D c x j (by omega) (by omega)
        have hL_le : L ≤ (2 : ℝ) ^ A_nat * L ^ A_nat := by
          have h1 : L ≤ L ^ A_nat := le_self_pow₀ hL1 (by omega)
          have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ A_nat := one_le_pow₀ (by norm_num)
          nlinarith only [h1, h2, hL1]
        linarith [habs, hDL', hL_le]
      calc ∑ j ∈ Finset.range (X + 1), (gAP D c x j) ^ 2
          ≤ ∑ _j ∈ Finset.range (X + 1), (2 * (2 : ℝ) ^ A_nat * L ^ A_nat) ^ 2 := Finset.sum_le_sum hterm
        _ = ((X : ℝ) + 1) * (2 * (2 : ℝ) ^ A_nat * L ^ A_nat) ^ 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
        _ ≤ (2 * (X : ℝ)) * (4 * (2 : ℝ) ^ (2 * A_nat) * L ^ (2 * A_nat)) := by
            have h1 : (2 * (2 : ℝ) ^ A_nat * L ^ A_nat) ^ 2 = 4 * (2 : ℝ) ^ (2 * A_nat) * L ^ (2 * A_nat) := by
              rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm A_nat 2]; norm_num
            rw [h1]; nlinarith only [hX1_pos, show 0 ≤ 4 * (2 : ℝ) ^ (2 * A_nat) * L ^ (2 * A_nat) by positivity]
        _ = 8 * (2 : ℝ) ^ (2 * A_nat) * (X : ℝ) * L ^ (2 * A_nat) := by ring
    have hprod : M ^ 2 * ∑ j ∈ Finset.range (X + 1), (gAP D c x j) ^ 2 ≤ (X : ℝ) ^ 3 / (y : ℝ) ^ 2 := by
      calc M ^ 2 * ∑ j ∈ Finset.range (X + 1), (gAP D c x j) ^ 2
          ≤ M ^ 2 * (8 * (2 : ℝ) ^ (2 * A_nat) * (X : ℝ) * L ^ (2 * A_nat)) :=
            mul_le_mul_of_nonneg_left hL2_bd (sq_nonneg M)
        _ = 72 * (2 : ℝ) ^ (4 * A_nat) * (X : ℝ) ^ 3 * L ^ (2 * A_nat) / L ^ (6 * A_nat + 28) := by
            dsimp [M]
            rw [div_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
            have h6 : (3 * A_nat + 14) * 2 = 6 * A_nat + 28 := by omega
            have h4 : (2 : ℝ) ^ (A_nat * 2) * (2 : ℝ) ^ (2 * A_nat) = (2 : ℝ) ^ (4 * A_nat) := by
              rw [← pow_add]; congr 1; omega
            rw [h6]
            calc 3 ^ 2 * (2 : ℝ) ^ (A_nat * 2) * (X : ℝ) ^ 2 / L ^ (6 * A_nat + 28) *
                  (8 * (2 : ℝ) ^ (2 * A_nat) * (X : ℝ) * L ^ (2 * A_nat))
                = 72 * ((2 : ℝ) ^ (A_nat * 2) * (2 : ℝ) ^ (2 * A_nat)) * (X : ℝ) ^ 3 * L ^ (2 * A_nat) /
                    L ^ (6 * A_nat + 28) := by ring
              _ = _ := by rw [h4]
        _ ≤ (X : ℝ) ^ 3 / (y : ℝ) ^ 2 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hpow_le : 72 * (2 : ℝ) ^ (4 * A_nat) * L ^ (2 * A_nat) *
                ((2 : ℝ) ^ (2 * A_nat) * L ^ (2 * A_nat)) ≤ L ^ (6 * A_nat + 28) := by
              have h26 : (2 : ℝ) ^ (4 * A_nat) * (2 : ℝ) ^ (2 * A_nat) = (2 : ℝ) ^ (6 * A_nat) := by
                rw [← pow_add]; congr 1; omega
              have hL4 : L ^ (2 * A_nat) * L ^ (2 * A_nat) = L ^ (4 * A_nat) := by
                rw [← pow_add]; congr 1; omega
              calc 72 * (2 : ℝ) ^ (4 * A_nat) * L ^ (2 * A_nat) * ((2 : ℝ) ^ (2 * A_nat) * L ^ (2 * A_nat))
                  = (72 * (2 : ℝ) ^ (6 * A_nat)) * L ^ (4 * A_nat) := by rw [← h26, ← hL4]; ring
                _ ≤ L ^ 28 * L ^ (4 * A_nat) := mul_le_mul_of_nonneg_right hlog_min (by positivity)
                _ = L ^ (4 * A_nat + 28) := by rw [← pow_add, add_comm]
                _ ≤ L ^ (6 * A_nat + 28) := pow_le_pow_right₀ hL1 (by omega)
            calc 72 * (2 : ℝ) ^ (4 * A_nat) * (X : ℝ) ^ 3 * L ^ (2 * A_nat) * (y : ℝ) ^ 2
                ≤ 72 * (2 : ℝ) ^ (4 * A_nat) * (X : ℝ) ^ 3 * L ^ (2 * A_nat) *
                    ((2 : ℝ) ^ (2 * A_nat) * L ^ (2 * A_nat)) := mul_le_mul_of_nonneg_left hy2_le (by positivity)
              _ = (X : ℝ) ^ 3 * (72 * (2 : ℝ) ^ (4 * A_nat) * L ^ (2 * A_nat) *
                    ((2 : ℝ) ^ (2 * A_nat) * L ^ (2 * A_nat))) := by ring
              _ ≤ (X : ℝ) ^ 3 * L ^ (6 * A_nat + 28) := mul_le_mul_of_nonneg_left hpow_le (by positivity)
    exact hprod.trans (div_le_div_of_nonneg_right
      (le_mul_of_one_le_left (show (0 : ℝ) ≤ (X : ℝ) ^ 3 by positivity) hkap4_ge1) (by positivity))
  set E : ℝ := (X : ℝ) / L ^ K_err
  set T : ℝ := 16 * ((Q : ℝ) / (X : ℝ)) * E ^ 4
  have hmaj_arc : ∀ q ∈ Finset.Icc 1 Q, ∀ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
      (∫ γ in (-((Q : ℝ) / ((q : ℝ) * (X : ℝ))))..((Q : ℝ) / ((q : ℝ) * (X : ℝ))),
        ‖F ((a : ℝ) / (q : ℝ) + γ)‖ ^ 4) ≤
      8 * (∫ γ in (-((Q : ℝ) / ((q : ℝ) * (X : ℝ))))..((Q : ℝ) / ((q : ℝ) * (X : ℝ))),
        ‖mcoefAP D c q a * (KcSPC.eF (-γ) * KcSPC.Kf (J_AP D c x) γ)‖ ^ 4) + T := by
    intro q hq a ha
    rw [Finset.mem_Icc] at hq
    rw [Finset.mem_filter] at ha
    set δ := (Q : ℝ) / ((q : ℝ) * (X : ℝ))
    have hδ0 : 0 ≤ δ := by positivity
    have hδQ : δ ≤ (Q : ℝ) / (X : ℝ) := by
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg Q) hXpos
      have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq.1
      nlinarith only [hq1R, hXpos]
    have hKc : Continuous fun γ => 8 * ‖mcoefAP D c q a * (KcSPC.eF (-γ) * KcSPC.Kf (J_AP D c x) γ)‖ ^ 4 := by
      unfold KcSPC.Kf KcSPC.eF; fun_prop
    have hFc' : Continuous fun γ : ℝ => ‖F ((a : ℝ) / (q : ℝ) + γ)‖ ^ 4 := by
      dsimp [F]; unfold KcSPC.expo KcSPC.eF; fun_prop
    have hG : Continuous fun γ => 8 * ‖mcoefAP D c q a * (KcSPC.eF (-γ) * KcSPC.Kf (J_AP D c x) γ)‖ ^ 4 + 8 * E ^ 4 :=
      hKc.add continuous_const
    have hpt : ∀ γ ∈ Set.Icc (-δ) δ,
        ‖F ((a : ℝ) / (q : ℝ) + γ)‖ ^ 4 ≤
          8 * ‖mcoefAP D c q a * (KcSPC.eF (-γ) * KcSPC.Kf (J_AP D c x) γ)‖ ^ 4 + 8 * E ^ 4 := by
      intro γ hγ
      have hγabs : |γ| ≤ δ := abs_le.mpr ⟨hγ.1, hγ.2⟩
      have h1 := hmaj x hx2 D c hD2 hDL hc1 hcD hc_cop q a hq.1 hq.2 ha.2 γ hγabs
      have h2 := norm_sub_norm_le (F ((a : ℝ) / (q : ℝ) + γ))
        (mcoefAP D c q a * (KcSPC.eF (-γ) * KcSPC.Kf (J_AP D c x) γ))
      have h3 := KcSPC.circle_pow4 ‖F ((a : ℝ) / (q : ℝ) + γ)‖
        ‖mcoefAP D c q a * (KcSPC.eF (-γ) * KcSPC.Kf (J_AP D c x) γ)‖ E
        (norm_nonneg _) (norm_nonneg _) (by positivity) (by linarith)
      linarith
    calc _ ≤ ∫ γ in (-δ)..δ, (8 * ‖mcoefAP D c q a * (KcSPC.eF (-γ) * KcSPC.Kf (J_AP D c x) γ)‖ ^ 4 + 8 * E ^ 4) :=
          intervalIntegral.integral_mono_on (by linarith) (hFc'.intervalIntegrable _ _) (hG.intervalIntegrable _ _) hpt
      _ = 8 * (∫ γ in (-δ)..δ, ‖mcoefAP D c q a * (KcSPC.eF (-γ) * KcSPC.Kf (J_AP D c x) γ)‖ ^ 4) + 2 * δ * (8 * E ^ 4) := by
          rw [intervalIntegral.integral_add (hKc.intervalIntegrable _ _) intervalIntegrable_const,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ 8 * (∫ γ in (-δ)..δ, ‖mcoefAP D c q a * (KcSPC.eF (-γ) * KcSPC.Kf (J_AP D c x) γ)‖ ^ 4) + T := by
          have : 2 * δ * (8 * E ^ 4) ≤ 2 * ((Q : ℝ) / (X : ℝ)) * (8 * E ^ 4) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          dsimp [T]; linarith
  have hsum1 := Finset.sum_le_sum fun q hq => Finset.sum_le_sum (hmaj_arc q hq)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum1
  have hTsum : ∑ q ∈ Finset.Icc 1 Q, ∑ _a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q), T ≤
      (KcSPC.kap D) ^ 4 * (X : ℝ) ^ 3 / (y : ℝ) ^ 2 := by
    have hT0 : 0 ≤ T := by positivity
    have hcard_bd : ∑ q ∈ Finset.Icc 1 Q, ∑ _a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q), T ≤
        2 * (Q : ℝ) ^ 2 * T := by
      have hin : ∀ q ∈ Finset.Icc 1 Q,
          ∑ _a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q), T ≤ 2 * (Q : ℝ) * T := by
        intro q hq
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ hT0
        have hc : (((Finset.range (q + 1)).filter (fun a => Nat.Coprime a q)).card : ℝ) ≤ (q : ℝ) + 1 := by
          exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range (q + 1))
        have hqR : (q : ℝ) ≤ Q := by exact_mod_cast (Finset.mem_Icc.mp hq).2
        linarith
      calc _ ≤ ∑ _q ∈ Finset.Icc 1 Q, (2 * (Q : ℝ) * T) := Finset.sum_le_sum hin
        _ = (Q : ℝ) * (2 * (Q : ℝ) * T) := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
        _ = 2 * (Q : ℝ) ^ 2 * T := by ring
    have h2Q2T : 2 * (Q : ℝ) ^ 2 * T ≤ (X : ℝ) ^ 3 / (y : ℝ) ^ 2 := by
      have heq : 2 * (Q : ℝ) ^ 2 * T = 32 * (Q : ℝ) ^ 3 * (X : ℝ) ^ 3 / L ^ (4 * K_err) := by
        dsimp [T, E]; rw [div_pow, ← pow_mul, mul_comm K_err 4]; field_simp [hXpos.ne', (show L ≠ 0 by linarith)]; ring
      rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
      have hQ3 : (Q : ℝ) ^ 3 ≤ (4 : ℝ) ^ (3 * B0) * L ^ (3 * B0) := by
        have h1 := pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ_le 3
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm B0 3] at h1
        exact h1
      calc 32 * (Q : ℝ) ^ 3 * (X : ℝ) ^ 3 * (y : ℝ) ^ 2
          ≤ 32 * ((4 : ℝ) ^ (3 * B0) * L ^ (3 * B0)) * (X : ℝ) ^ 3 * ((2 : ℝ) ^ (2 * A_nat) * L ^ (2 * A_nat)) := by gcongr
        _ = (X : ℝ) ^ 3 * ((32 * (2 : ℝ) ^ (2 * A_nat) * (4 : ℝ) ^ (3 * B0)) * (L ^ (3 * B0) * L ^ (2 * A_nat))) := by ring
        _ ≤ (X : ℝ) ^ 3 * (L ^ (4 * K_err - 3 * B0 - 2 * A_nat) * (L ^ (3 * B0) * L ^ (2 * A_nat))) := by gcongr
        _ = (X : ℝ) ^ 3 * L ^ (4 * K_err) := by
            rw [← pow_add, ← pow_add]
            congr 2; dsimp [K_err]; omega
    exact hcard_bd.trans (h2Q2T.trans (div_le_div_of_nonneg_right
      (le_mul_of_one_le_left (show (0 : ℝ) ≤ (X : ℝ) ^ 3 by positivity) hkap4_ge1) (by positivity)))
  have hmi := hmint x hx3 D c y hD2 hy2 hpyD hDL hc1 hcD
  have hR_eq : (8 * Cm + 2) * (KcSPC.kap D) ^ 4 * (X : ℝ) ^ 3 / (y : ℝ) ^ 2 =
      8 * (Cm * (KcSPC.kap D) ^ 4 * (X : ℝ) ^ 3 / (y : ℝ) ^ 2) +
      (KcSPC.kap D) ^ 4 * (X : ℝ) ^ 3 / (y : ℝ) ^ 2 +
      (KcSPC.kap D) ^ 4 * (X : ℝ) ^ 3 / (y : ℝ) ^ 2 := by ring
  rw [hR_eq]
  linarith [hsplit, hminorT, hsum1, hTsum, hmi]

/-- Prefix fourth-moment bound for `gAP D c x` for ALL `x ≤ ⌊h⌋₊`, handling both `x ≥ √h` and `x < √h`. -/
lemma prefix_fourth_gAP (A : ℝ) (hA : 1 ≤ A) :
    ∃ (C : ℝ) (H0 : ℝ), 0 < C ∧ 16 ≤ H0 ∧
      ∀ (h z : ℝ) (D c x : ℕ), H0 ≤ h → 2 ≤ z →
        2 ≤ D → (D : ℝ) ≤ (Real.log h) ^ A → primorial ⌊z⌋₊ ∣ D →
        1 ≤ c → c < D → Nat.Coprime c D → x ≤ ⌊h⌋₊ →
        ∫ β in (0 : ℝ)..1, ‖KcSPC.expo (⌊h⌋₊ / D) (gAP D c x) β‖ ^ 4 ≤
          C * (KcSPC.kap D) ^ 4 * (h / (D : ℝ)) ^ 3 / z ^ 2 := by
  set A_nat := Nat.ceil A
  have hAnat1 : 1 ≤ A_nat := by
    have : (1 : ℝ) ≤ A_nat := hA.trans (Nat.le_ceil A)
    exact_mod_cast this
  obtain ⟨C1, hC1, X0, hX0_16, hcirc⟩ := circle_prefix_gAP A_nat hAnat1
  have hev : ∀ᶠ h : ℝ in Filter.atTop,
      16 ≤ h ∧
      (X0 : ℝ) ^ 2 ≤ h ∧
      (Real.log h) ^ A ≤ Real.sqrt h ∧
      (Real.log h) ^ (6 * A_nat) ≤ h ^ (3 / 2 : ℝ) := by
    have h1 := isLittleO_log_rpow_rpow_atTop (6 * A_nat : ℝ) (show (0 : ℝ) < 3 / 2 by norm_num)
    have h2 := isLittleO_log_rpow_rpow_atTop A (show (0 : ℝ) < 1 / 2 by norm_num)
    filter_upwards [h1.bound (show (0 : ℝ) < 1 by norm_num),
      h2.bound (show (0 : ℝ) < 1 by norm_num),
      Filter.eventually_ge_atTop (max 16 ((X0 : ℝ) ^ 2))] with h hb1 hb2 hmax
    have h16 : 16 ≤ h := le_trans (le_max_left _ _) hmax
    have hX02 : (X0 : ℝ) ^ 2 ≤ h := le_trans (le_max_right _ _) hmax
    have hh0 : 0 < h := by linarith
    have hL0 : 0 ≤ Real.log h := Real.log_nonneg (by linarith)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0 _), Real.norm_of_nonneg (Real.rpow_nonneg hh0.le _)] at hb1 hb2
    refine ⟨h16, hX02, ?_, ?_⟩
    · rw [Real.sqrt_eq_rpow]; linarith
    · rw [← Real.rpow_natCast]; push_cast; linarith
  obtain ⟨H0, hH0⟩ := Filter.eventually_atTop.mp hev
  refine ⟨4 * C1 + 512, max H0 16, by positivity, le_max_right _ _, ?_⟩
  intro h z D c x hh hz hD2 hDL hpyD hc1 hcD hc_cop hxh
  obtain ⟨h16, hX02, hLA_sqrt, hpow_bd⟩ := hH0 h (le_trans (le_max_left _ _) hh)
  have hh0 : 0 < h := by linarith
  have hz0 : 0 < z := by linarith
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hkap_ge1 : (1 : ℝ) ≤ KcSPC.kap D := by
    unfold KcSPC.kap
    have hphi_pos : (0 : ℝ) < Nat.totient D := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < D)
    have hphi_le : (Nat.totient D : ℝ) ≤ D := by exact_mod_cast Nat.totient_le D
    exact (one_le_div hphi_pos).mpr hphi_le
  have hkap4_ge1 : (1 : ℝ) ≤ (KcSPC.kap D) ^ 4 := one_le_pow₀ hkap_ge1
  have hdiv_le : x / D ≤ ⌊h⌋₊ / D := Nat.div_le_div_right hxh
  simp_rw [expo_gAP_prefix D c x (⌊h⌋₊ / D) (by omega) hdiv_le]
  set y := ⌊z⌋₊
  have hy2 : 2 ≤ y := Nat.le_floor (by exact_mod_cast hz)
  have hz2y : z ≤ 2 * (y : ℝ) := by
    have h1 : z < (y : ℝ) + 1 := Nat.lt_floor_add_one z
    have h2 : (2 : ℝ) ≤ y := by exact_mod_cast hy2
    linarith
  have hL1 : 1 ≤ Real.log h := by
    rw [Real.le_log_iff_exp_le hh0]; linarith [Real.exp_one_lt_d9]
  have hLA_le : (Real.log h) ^ A ≤ (Real.log h) ^ A_nat := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hL1 (Nat.le_ceil A)
  have hx_le_h : (x : ℝ) ≤ h := (Nat.cast_le.mpr hxh).trans (Nat.floor_le hh0.le)
  have hXD_le : ((x / D : ℕ) : ℝ) ≤ h / (D : ℝ) := by
    have h1 : ((x / D : ℕ) : ℝ) ≤ (x : ℝ) / (D : ℝ) := Nat.cast_div_le
    exact h1.trans (div_le_div_of_nonneg_right hx_le_h hDpos.le)
  by_cases hbig : Real.sqrt h ≤ (x : ℝ)
  · have hx_ge_X0 : X0 ≤ x := by
      have h1 : (X0 : ℝ) ≤ Real.sqrt h := Real.le_sqrt_of_sq_le hX02
      exact_mod_cast h1.trans hbig
    have hDL_x : (D : ℝ) ≤ (2 * Real.log (x : ℝ)) ^ A_nat := by
      have hlog_h : Real.log h ≤ 2 * Real.log (x : ℝ) := by
        have h1 : h ≤ (x : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ (Real.sqrt_nonneg h) hbig 2
          rwa [Real.sq_sqrt hh0.le] at this
        have h2 := Real.log_le_log hh0 h1
        rw [Real.log_pow] at h2; push_cast at h2; exact h2
      exact hDL.trans (hLA_le.trans (pow_le_pow_left₀ (by linarith) hlog_h A_nat))
    have hci := hcirc x hx_ge_X0 D c y hD2 hy2 hpyD hDL_x hc1 hcD hc_cop
    have hstep : C1 * (KcSPC.kap D) ^ 4 * ((x / D : ℕ) : ℝ) ^ 3 / (y : ℝ) ^ 2 ≤
        4 * C1 * (KcSPC.kap D) ^ 4 * (h / (D : ℝ)) ^ 3 / z ^ 2 := by
      have hy_pos : (0 : ℝ) < y := by exact_mod_cast (show 0 < y by omega)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hX3 : ((x / D : ℕ) : ℝ) ^ 3 ≤ (h / (D : ℝ)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hXD_le 3
      have hzz : z ^ 2 ≤ 4 * (y : ℝ) ^ 2 := by nlinarith
      calc C1 * (KcSPC.kap D) ^ 4 * ((x / D : ℕ) : ℝ) ^ 3 * z ^ 2
          ≤ C1 * (KcSPC.kap D) ^ 4 * (h / (D : ℝ)) ^ 3 * (4 * (y : ℝ) ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hX3 (by positivity)) hzz (sq_nonneg z) (by positivity)
        _ = 4 * C1 * (KcSPC.kap D) ^ 4 * (h / (D : ℝ)) ^ 3 * (y : ℝ) ^ 2 := by ring
    refine hci.trans (hstep.trans ?_)
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hnn : 0 ≤ 512 * (KcSPC.kap D) ^ 4 * (h / (D : ℝ)) ^ 3 := by positivity
    linarith
  · push_neg at hbig
    set X := x / D
    have htr := KcSPC.fourth_trivial X (gAP D c x)
    have hL_bound : ∀ j : ℕ, |gAP D c x j| ≤ 2 * (Real.log h) ^ A_nat := by
      intro j
      rcases Nat.eq_zero_or_pos x with rfl | hxpos
      · unfold gAP; rw [if_neg (by omega), abs_zero]; positivity
      · have habs := gAP_abs_le D c x j (by omega) hxpos
        have hlogx : Real.log (x : ℝ) ≤ Real.log h := Real.log_le_log (by exact_mod_cast hxpos) hx_le_h
        have hlog_le : Real.log h ≤ (Real.log h) ^ A_nat := le_self_pow₀ hL1 (by omega)
        linarith [habs, hlogx, hDL, hLA_le, hlog_le]
    have hsum1 : ∑ k ∈ Finset.range (X + 1), |gAP D c x k| ≤ ((X : ℝ) + 1) * (2 * (Real.log h) ^ A_nat) := by
      calc _ ≤ ∑ _k ∈ Finset.range (X + 1), (2 * (Real.log h) ^ A_nat) := Finset.sum_le_sum fun k _ => hL_bound k
        _ = ((X : ℝ) + 1) * (2 * (Real.log h) ^ A_nat) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have hsum2 : ∑ k ∈ Finset.range (X + 1), (gAP D c x k) ^ 2 ≤ ((X : ℝ) + 1) * (2 * (Real.log h) ^ A_nat) ^ 2 := by
      calc _ ≤ ∑ _k ∈ Finset.range (X + 1), (2 * (Real.log h) ^ A_nat) ^ 2 := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hL_bound k) 2
        _ = ((X : ℝ) + 1) * (2 * (Real.log h) ^ A_nat) ^ 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have hint_le : ∫ β in (0 : ℝ)..1, ‖KcSPC.expo X (gAP D c x) β‖ ^ 4 ≤
        ((X : ℝ) + 1) ^ 3 * (2 * (Real.log h) ^ A_nat) ^ 4 := by
      have h0 : 0 ≤ ∑ k ∈ Finset.range (X + 1), |gAP D c x k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have h20 : 0 ≤ ∑ k ∈ Finset.range (X + 1), (gAP D c x k) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc _ ≤ _ := htr
        _ ≤ (((X : ℝ) + 1) * (2 * (Real.log h) ^ A_nat)) ^ 2 *
              (((X : ℝ) + 1) * (2 * (Real.log h) ^ A_nat) ^ 2) :=
            mul_le_mul (pow_le_pow_left₀ h0 hsum1 2) hsum2 h20 (sq_nonneg _)
        _ = ((X : ℝ) + 1) ^ 3 * (2 * (Real.log h) ^ A_nat) ^ 4 := by ring
    have hX1_le : (X : ℝ) + 1 ≤ 2 * Real.sqrt h / (D : ℝ) := by
      have hX_lt : (X : ℝ) ≤ Real.sqrt h / (D : ℝ) := by
        have h1 : ((x / D : ℕ) : ℝ) ≤ (x : ℝ) / (D : ℝ) := Nat.cast_div_le
        exact h1.trans (div_le_div_of_nonneg_right hbig.le hDpos.le)
      have h1_le : (1 : ℝ) ≤ Real.sqrt h / (D : ℝ) :=
        (one_le_div hDpos).mpr (hDL.trans hLA_sqrt)
      rw [mul_div_assoc]; linarith
    have hX1_3 : ((X : ℝ) + 1) ^ 3 ≤ 8 * (Real.sqrt h) ^ 3 / (D : ℝ) ^ 3 := by
      have h1 := pow_le_pow_left₀ (by positivity) hX1_le 3
      rw [div_pow, mul_pow] at h1
      norm_num at h1; exact h1
    have hz_le : z ≤ 2 * (Real.log h) ^ A_nat := by
      have hyD : (y : ℝ) ≤ (D : ℝ) :=
        by exact_mod_cast (KcSPC.circle_primorial_ge y hy2).trans (Nat.le_of_dvd (by omega) hpyD)
      linarith [hz2y, hyD, hDL, hLA_le]
    have hz2_le : z ^ 2 ≤ 4 * (Real.log h) ^ (2 * A_nat) := by
      have h1 := pow_le_pow_left₀ hz0.le hz_le 2
      rw [mul_pow, ← pow_mul, mul_comm A_nat 2] at h1
      norm_num at h1; exact h1
    have hsqrt3 : (Real.sqrt h) ^ 3 = h ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hh0.le]; norm_num
    have hmul_h3 : h ^ (3 / 2 : ℝ) * h ^ (3 / 2 : ℝ) = h ^ 3 := by
      rw [← Real.rpow_add hh0]; norm_num
    have hfinal : ((X : ℝ) + 1) ^ 3 * (2 * (Real.log h) ^ A_nat) ^ 4 * z ^ 2 ≤
        512 * (h / (D : ℝ)) ^ 3 := by
      have h4pow : (2 * (Real.log h) ^ A_nat) ^ 4 * (4 * (Real.log h) ^ (2 * A_nat)) =
          64 * (Real.log h) ^ (6 * A_nat) := by
        rw [mul_pow, ← pow_mul]
        calc 2 ^ 4 * (Real.log h) ^ (A_nat * 4) * (4 * (Real.log h) ^ (2 * A_nat))
            = 64 * ((Real.log h) ^ (A_nat * 4) * (Real.log h) ^ (2 * A_nat)) := by ring
          _ = 64 * (Real.log h) ^ (6 * A_nat) := by rw [← pow_add]; congr 2; omega
      calc ((X : ℝ) + 1) ^ 3 * (2 * (Real.log h) ^ A_nat) ^ 4 * z ^ 2
          ≤ (8 * (Real.sqrt h) ^ 3 / (D : ℝ) ^ 3) * (2 * (Real.log h) ^ A_nat) ^ 4 *
              (4 * (Real.log h) ^ (2 * A_nat)) := by gcongr
        _ = 512 * (h ^ (3 / 2 : ℝ) * (Real.log h) ^ (6 * A_nat)) / (D : ℝ) ^ 3 := by
            rw [hsqrt3, mul_assoc (8 * h ^ (3 / 2 : ℝ) / (D : ℝ) ^ 3), h4pow]; ring
        _ ≤ 512 * (h ^ (3 / 2 : ℝ) * h ^ (3 / 2 : ℝ)) / (D : ℝ) ^ 3 := by gcongr
        _ = 512 * (h / (D : ℝ)) ^ 3 := by rw [hmul_h3, div_pow]; ring
    have hdiv : ((X : ℝ) + 1) ^ 3 * (2 * (Real.log h) ^ A_nat) ^ 4 ≤
        512 * (h / (D : ℝ)) ^ 3 / z ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; exact hfinal
    refine hint_le.trans (hdiv.trans ?_)
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h1 : 512 * (h / (D : ℝ)) ^ 3 ≤ 512 * (KcSPC.kap D) ^ 4 * (h / (D : ℝ)) ^ 3 := by
      have hm := mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (show (0 : ℝ) ≤ (h / (D : ℝ)) ^ 3 by positivity) hkap4_ge1)
        (show (0 : ℝ) ≤ 512 by norm_num)
      linarith
    have h2 : 0 ≤ 4 * C1 * (KcSPC.kap D) ^ 4 * (h / (D : ℝ)) ^ 3 := by positivity
    linarith

/-- Fourth-moment correlation energy bound for `gAP D c x2 - gAP D c x1` along `k ∈ [1, ⌊h⌋₊ / D]`. -/
lemma energy_interval_gAP (A : ℝ) (hA : 1 ≤ A) :
    ∃ (C : ℝ) (H0 : ℝ), 0 < C ∧ 16 ≤ H0 ∧
      ∀ (h z : ℝ) (D c x1 x2 : ℕ), H0 ≤ h → 2 ≤ z →
        2 ≤ D → (D : ℝ) ≤ (Real.log h) ^ A → primorial ⌊z⌋₊ ∣ D →
        1 ≤ c → c < D → Nat.Coprime c D → x1 ≤ x2 → x2 ≤ ⌊h⌋₊ →
        ∑ k ∈ Finset.Icc 1 (⌊h⌋₊ / D),
            (KcSPC.corr (⌊h⌋₊ / D) (fun j => gAP D c x2 j - gAP D c x1 j) k) ^ 2 ≤
          C * (KcSPC.kap D) ^ 4 * (h / (D : ℝ)) ^ 3 / z ^ 2 := by
  obtain ⟨C, H0, hC, hH0, hpf⟩ := prefix_fourth_gAP A hA
  refine ⟨16 * C, H0, by positivity, hH0, ?_⟩
  intro h z D c x1 x2 hh hz hD2 hDL hpyD hc1 hcD hc_cop hx12 hx2
  set H_D := ⌊h⌋₊ / D
  have ha : ∀ j, H_D < j → (fun j => gAP D c x2 j - gAP D c x1 j) j = 0 := by
    intro j hj
    dsimp only
    have h1 : x2 / D ≤ H_D := Nat.div_le_div_right hx2
    have h2 : x1 / D ≤ H_D := Nat.div_le_div_right (le_trans hx12 hx2)
    rw [gAP_eq_zero_of_gt D c x2 j (by omega) (by omega),
      gAP_eq_zero_of_gt D c x1 j (by omega) (by omega), sub_self]
  have hE := KcSPC.energy_le_integral H_D (fun j => gAP D c x2 j - gAP D c x1 j) ha
  have hS := KcSPC.fourth_sub H_D (gAP D c x2) (gAP D c x1)
  have p2 := hpf h z D c x2 hh hz hD2 hDL hpyD hc1 hcD hc_cop hx2
  have p1 := hpf h z D c x1 hh hz hD2 hDL hpyD hc1 hcD hc_cop (le_trans hx12 hx2)
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 H_D, (KcSPC.corr H_D (fun j => gAP D c x2 j - gAP D c x1 j) k) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have heq : 16 * C * (KcSPC.kap D) ^ 4 * (h / (D : ℝ)) ^ 3 / z ^ 2 =
      8 * (C * (KcSPC.kap D) ^ 4 * (h / (D : ℝ)) ^ 3 / z ^ 2 +
        C * (KcSPC.kap D) ^ 4 * (h / (D : ℝ)) ^ 3 / z ^ 2) := by ring
  rw [heq]
  linarith [hE, hS, p1, p2, hsum_nn]

end KcProgComp
