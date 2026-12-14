import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.PrimeGeometry
import Mathlib
import Main
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.High
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q3Terminal
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q5Terminal
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q13Terminal
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q47Terminal
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d
import Conjectures.Cuts.Task1e6f865cb896baafce502f88

section
noncomputable section
namespace AP3361

open Real Complex Finset Filter Metric Set MeasureTheory ArithmeticFunction
open scoped BigOperators Topology Classical
open Conjectures.Goldbach.GmUnsmoothPsiApAux PrimePowerAP.FourPole
open private PrimePowerAP.FourPole.avgQ_primeAvg_le
  PrimePowerAP.FourPole.log_pow_div_sqrt_antitone
  PrimePowerAP.FourPole.tail_bound_of_grh
  PrimePowerAP.FourPole.sum_range_modEq_eq_psiAP
  from Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.High

private theorem primeSlabChecks :
    ∀ q ∈ (Finset.Icc 3 51).filter Nat.Prime,
      checkSlabD 11000000000000 14708000000000 q = true ∧
      checkSlabD 14708000000000 110000000000000 q = true := by
  decide +kernel

/-- The four-pole estimate on any interval certified by the integer test.
The calculation is adapted from PrimePowerAP.FourPole.slab_bound. -/
theorem checkedSlabBound (hGRH : GRHHyp) {d a n xl xr : ℕ}
    (hd3 : 3 ≤ d) (hd99 : d ≤ 99) (hodd : Odd d) (ha : Nat.Coprime a d)
    (hxl13 : 9000000000000 ≤ xl) (hxl_n : xl ≤ n) (hn_xr : n ≤ xr)
    (hchk : checkSlabD xl xr d = true) :
    |psiAP (n : ℝ) d a - (n : ℝ) / (d.totient : ℝ)| ≤
      (n : ℝ) / (3361 * Real.log (n : ℝ)) := by
  have : NeZero d := ⟨by omega⟩
  simp only [checkSlabD, decide_eq_true_eq] at hchk
  obtain ⟨hpf_card, hnum_nn, hL_ok, hZ_ok, herr_ok⟩ := hchk
  have hpf2 : d.primeFactors.card ≤ 2 := by
    have hpf_eq : d.primeFactors = d.divisors.filter Nat.Prime := by
      ext p; simp only [Nat.mem_primeFactors, Finset.mem_filter, Nat.mem_divisors]; tauto
    rwa [hpf_eq]
  set x : ℝ := (n : ℝ)
  have hx13 : (9000000000000 : ℝ) ≤ x := by dsimp [x]; exact_mod_cast (show 9000000000000 ≤ n by omega)
  have hmain := psiAP_abs_le_of_all_hadamard hGRH hd3 hodd (by omega) hpf2 ha hx13
  dsimp only at hmain
  set φ : ℝ := (d.totient : ℝ)
  set ph : ℕ := d.totient
  set c : ℕ := 4 * ph
  set δ : ℝ := 4 * φ / Real.sqrt x
  set L : ℝ := Real.log (2 / δ)
  set avgQ : ℝ := (∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ)) / φ
  set sx_lo : ℕ := Nat.sqrt xl
  set sx_hi : ℕ := isqrtHi xr
  have hph2 : 2 ≤ ph := totient_ge_two_of_three_le hd3
  have hφ0 : 0 < φ := by dsimp [φ]; exact_mod_cast (by omega : 0 < ph)
  have hxl0 : 0 < xl := by omega
  have hxr0 : 0 < xr := by omega
  have hxl_x : (xl : ℝ) ≤ x := by dsimp [x]; exact_mod_cast hxl_n
  have hx_xr : x ≤ (xr : ℝ) := by dsimp [x]; exact_mod_cast hn_xr
  have hsx_lo_pos : 0 < sx_lo := Nat.sqrt_pos.mpr hxl0
  have hsx_lo_le : (sx_lo : ℝ) ≤ Real.sqrt x :=
    (isqrt_le_sqrt xl).trans (Real.sqrt_le_sqrt hxl_x)
  have hsx_le_hi : Real.sqrt x ≤ (sx_hi : ℝ) :=
    (Real.sqrt_le_sqrt hx_xr).trans (sqrt_le_isqrtHi xr)
  have hsx_pos : 0 < Real.sqrt x := lt_of_lt_of_le (by exact_mod_cast hsx_lo_pos) hsx_lo_le
  have hsx_hi_pos : 0 < (sx_hi : ℝ) := lt_of_lt_of_le hsx_pos hsx_le_hi
  have hceil : ∀ a b : ℕ, 0 < b → (a : ℝ) / (b : ℝ) ≤ (ceilDiv a b : ℝ) := by
    intro a b hb
    rw [div_le_iff₀ (by exact_mod_cast hb)]
    have hlt := Nat.lt_div_mul_add (a := a + b - 1) hb
    have hle : a ≤ ceilDiv a b * b := by unfold ceilDiv; omega
    exact_mod_cast hle
  obtain ⟨hQ_le, hP_le⟩ := PrimePowerAP.FourPole.avgQ_primeAvg_le hd3 hd99 hnum_nn
  have hQ_nn : 0 ≤ avgQ := by
    dsimp [avgQ]
    rw [← (sum_log_conductor_eq (d := d)).1]
    exact div_nonneg (Finset.sum_nonneg fun χ _ => Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero)) hφ0.le
  -- 3. L ≤ L_hi / 10^6 and 2 ≤ L
  set L_hi : ℕ := logHi (2 * sx_hi) - logLo c
  have hL_le : L ≤ (L_hi : ℝ) / 10 ^ 6 := by
    have h2δ : 2 / δ = 2 * Real.sqrt x / (c : ℝ) := by
      dsimp [δ, c, ph, φ]; push_cast; field_simp [hsx_pos.ne', hφ0.ne']
    have hle : 2 / δ ≤ ((2 * sx_hi : ℕ) : ℝ) / (c : ℝ) := by
      rw [h2δ]; push_cast; gcongr
    have hlog1 : L ≤ Real.log ((2 * sx_hi : ℕ) : ℝ) - Real.log (c : ℝ) := by
      have h2sx_ne : ((2 * sx_hi : ℕ) : ℝ) ≠ 0 := by push_cast; positivity
      have hc_ne : (c : ℝ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
      dsimp [L]
      calc Real.log (2 / δ) ≤ Real.log (((2 * sx_hi : ℕ) : ℝ) / (c : ℝ)) :=
            Real.log_le_log (by positivity) hle
        _ = Real.log ((2 * sx_hi : ℕ) : ℝ) - Real.log (c : ℝ) := Real.log_div h2sx_ne hc_ne
    have hsx_hi_1 : 1 ≤ sx_hi := by
      have h1 : (1 : ℝ) ≤ (sx_hi : ℝ) := by
        have hsq1 : (1 : ℝ) ≤ Real.sqrt (xr : ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 1 ≤ xr))
        exact hsq1.trans (sqrt_le_isqrtHi xr)
      exact_mod_cast h1
    have ha := (logLo_le_log_le_logHi (n := 2 * sx_hi) (by omega)).2
    have hb := (logLo_le_log_le_logHi (n := c) (by omega)).1
    have hsub : (L_hi : ℝ) = (logHi (2 * sx_hi) : ℝ) - (logLo c : ℝ) := by
      dsimp [L_hi]; rw [Nat.cast_sub hL_ok]
    rw [hsub]; linarith only [hlog1, ha, hb]
  have hL_ge2 : (2 : ℝ) ≤ L := by
    have h2δ_ge : (100 : ℝ) ≤ 2 / δ := by
      dsimp [δ]
      rw [le_div_iff₀ (by positivity)]
      have hφ100 : φ ≤ 100 := by dsimp [φ]; exact_mod_cast (Nat.totient_le d).trans (by omega)
      have hsx13 : (3000000 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by norm_num; linarith only [hx13])
      have h1 : 4 * φ / Real.sqrt x ≤ 400 / 3000000 := by
        calc 4 * φ / Real.sqrt x ≤ 400 / Real.sqrt x := by gcongr; linarith only [hφ100]
          _ ≤ 400 / 3000000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsx13
      linarith only [h1]
    have hlog100 : (2 : ℝ) ≤ Real.log 100 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have h2e : Real.exp 2 ≤ (3 : ℝ) ^ 2 := by
        rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 2
      linarith only [h2e]
    exact hlog100.trans (Real.log_le_log (by norm_num) h2δ_ge)
  -- 4. Bound Z_core using monotone quadratic in L and Q!
  set Q_hi : ℕ := avgQHi1e6 d
  set P_hi : ℕ := primeAvgHi1e6 d
  set t_quad : ℕ := ceilDiv (159156 * L_hi * L_hi + 318311 * Q_hi * L_hi) (10 ^ 12)
  set t_linQ : ℕ := ceilDiv (628000 * Q_hi) (10 ^ 6)
  set t_pole : ℕ := ceilDiv 6688676 ph
  set t_linL : ℕ := (486500 * L_hi) / (10 ^ 6)
  set Z_core_N : ℕ := t_quad + t_linQ + t_pole + P_hi - t_linL - 728600
  have hpi_inv1 : 1 / Real.pi ≤ 318311 / 10 ^ 6 := by
    calc 1 / Real.pi ≤ 1 / 3.141592 := one_div_le_one_div_of_le (by norm_num) Real.pi_gt_d6.le
      _ ≤ 318311 / 10 ^ 6 := by norm_num
  have hpi_inv2 : 1 / (2 * Real.pi) ≤ 159156 / 10 ^ 6 := by
    calc 1 / (2 * Real.pi) ≤ 1 / (2 * 3.141592) := one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_d6])
      _ ≤ 159156 / 10 ^ 6 := by norm_num
  set Z_core_R : ℝ := (1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * avgQ * L - 0.4865 * L + 0.6280 * avgQ -
      0.7286 + 6.688676 / φ + primePoleSum d / φ
  have hZcore_le : Z_core_R ≤ (Z_core_N : ℝ) / 10 ^ 6 := by
    have hL_mono : (1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * avgQ * L - 0.4865 * L ≤
        (1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6) ^ 2 + (1 / Real.pi) * avgQ * ((L_hi : ℝ) / 10 ^ 6) -
        0.4865 * ((L_hi : ℝ) / 10 ^ 6) := by
      have hdL : 0 ≤ (L_hi : ℝ) / 10 ^ 6 - L := by linarith
      have hslope : 0 ≤ (1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6 + L) + (1 / Real.pi) * avgQ - 0.4865 := by
        have hinv_lo : 1 / (3.1416 : ℝ) ≤ 1 / Real.pi := one_div_le_one_div_of_le Real.pi_pos Real.pi_lt_d4.le
        have h1 : (1 / (2 * Real.pi)) * 4 ≤ (1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6 + L) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h2 : (1 / (2 * Real.pi)) * 4 = 2 * (1 / Real.pi) := by ring
        have h3 : 0 ≤ (1 / Real.pi) * avgQ := by positivity
        linarith only [hinv_lo, h1, h2, h3]
      have hprod := mul_nonneg hslope hdL
      linarith only [hprod, show ((1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6 + L) + (1 / Real.pi) * avgQ - 0.4865) *
          ((L_hi : ℝ) / 10 ^ 6 - L) =
          ((1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6) ^ 2 + (1 / Real.pi) * avgQ * ((L_hi : ℝ) / 10 ^ 6) -
           0.4865 * ((L_hi : ℝ) / 10 ^ 6)) -
          ((1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * avgQ * L - 0.4865 * L) by ring]
    have hquad_le : (1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6) ^ 2 + (1 / Real.pi) * avgQ * ((L_hi : ℝ) / 10 ^ 6) ≤
        (t_quad : ℝ) / 10 ^ 6 := by
      have h1 : (1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6) ^ 2 ≤ (159156 / 10 ^ 6 : ℝ) * ((L_hi : ℝ) / 10 ^ 6) ^ 2 :=
        mul_le_mul_of_nonneg_right hpi_inv2 (by positivity)
      have h2 : (1 / Real.pi) * avgQ * ((L_hi : ℝ) / 10 ^ 6) ≤
          (318311 / 10 ^ 6 : ℝ) * ((Q_hi : ℝ) / 10 ^ 6) * ((L_hi : ℝ) / 10 ^ 6) := by
        have ha := mul_le_mul hpi_inv1 hQ_le hQ_nn (by norm_num)
        exact mul_le_mul_of_nonneg_right ha (by positivity)
      have hcd := hceil (159156 * L_hi * L_hi + 318311 * Q_hi * L_hi) (10 ^ 12) (by norm_num)
      push_cast at hcd
      have hcd1 : (159156 * (L_hi : ℝ) * (L_hi : ℝ) + 318311 * (Q_hi : ℝ) * (L_hi : ℝ)) / 10 ^ 12 ≤ (t_quad : ℝ) := by
        dsimp only [t_quad]; norm_num at hcd ⊢; exact hcd
      have heq : (159156 / 10 ^ 6 : ℝ) * ((L_hi : ℝ) / 10 ^ 6) ^ 2 +
          (318311 / 10 ^ 6 : ℝ) * ((Q_hi : ℝ) / 10 ^ 6) * ((L_hi : ℝ) / 10 ^ 6) =
          ((159156 * (L_hi : ℝ) * (L_hi : ℝ) + 318311 * (Q_hi : ℝ) * (L_hi : ℝ)) / 10 ^ 12) / 10 ^ 6 := by ring
      have hcd' : ((159156 * (L_hi : ℝ) * (L_hi : ℝ) + 318311 * (Q_hi : ℝ) * (L_hi : ℝ)) / 10 ^ 12) / 10 ^ 6 ≤
          (t_quad : ℝ) / 10 ^ 6 := div_le_div_of_nonneg_right hcd1 (by norm_num)
      linarith only [h1, h2, heq, hcd']
    have hlinQ_le : 0.6280 * avgQ ≤ (t_linQ : ℝ) / 10 ^ 6 := by
      have h1 : 0.6280 * avgQ ≤ 0.6280 * ((Q_hi : ℝ) / 10 ^ 6) := mul_le_mul_of_nonneg_left hQ_le (by norm_num)
      have hcd := hceil (628000 * Q_hi) (10 ^ 6) (by norm_num)
      push_cast at hcd
      have hcd1 : (628000 * (Q_hi : ℝ)) / 10 ^ 6 ≤ (t_linQ : ℝ) := by
        dsimp only [t_linQ]; norm_num at hcd ⊢; exact hcd
      have hcd' : ((628000 * (Q_hi : ℝ)) / 10 ^ 6) / 10 ^ 6 ≤ (t_linQ : ℝ) / 10 ^ 6 :=
        div_le_div_of_nonneg_right hcd1 (by norm_num)
      linarith only [h1, hcd', show 0.6280 * ((Q_hi : ℝ) / 10 ^ 6) = ((628000 * (Q_hi : ℝ)) / 10 ^ 6) / 10 ^ 6 by ring]
    have hpole_le : 6.688676 / φ ≤ (t_pole : ℝ) / 10 ^ 6 := by
      have hcd := hceil 6688676 ph (by omega)
      have hcd' : ((6688676 : ℝ) / (ph : ℝ)) / 10 ^ 6 ≤ (t_pole : ℝ) / 10 ^ 6 :=
        div_le_div_of_nonneg_right hcd (by norm_num)
      have : 6.688676 / φ = ((6688676 : ℝ) / (ph : ℝ)) / 10 ^ 6 := by dsimp [φ, ph]; ring
      linarith only [hcd', this]
    have hlinL_ge : (t_linL : ℝ) / 10 ^ 6 ≤ 0.4865 * ((L_hi : ℝ) / 10 ^ 6) := by
      have hdm : ((t_linL : ℝ) * (10 ^ 6 : ℝ)) ≤ (486500 * L_hi : ℕ) := by
        exact_mod_cast Nat.div_mul_le_self (486500 * L_hi) (10 ^ 6)
      push_cast at hdm; linarith only [hdm]
    have hZN_cast : (Z_core_N : ℝ) = (t_quad : ℝ) + (t_linQ : ℝ) + (t_pole : ℝ) + (P_hi : ℝ) - (t_linL : ℝ) - 728600 := by
      dsimp [Z_core_N]
      have h1 : t_linL ≤ t_quad + t_linQ + t_pole + P_hi := by omega
      have h2 : 728600 ≤ t_quad + t_linQ + t_pole + P_hi - t_linL := by omega
      rw [Nat.cast_sub h2, Nat.cast_sub h1]; push_cast; ring
    rw [hZN_cast]
    dsimp [Z_core_R]
    linarith only [hL_mono, hquad_le, hlinQ_le, hpole_le, hP_le, hlinL_ge]
  -- 5. Bound total error by (Z_tot + extra + smooth) / 10^6 ≤ target / 10^6 ≤ √x / (3361 * log x)
  have hδ_hi : δ ≤ (c : ℝ) / (sx_lo : ℝ) := by
    dsimp [δ, c, ph, φ]; push_cast
    exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hsx_lo_pos) hsx_lo_le
  have hZtot_le : (1 + 0.55 * δ) * Z_core_R ≤ ((Z_core_N + ceilDiv (55 * c * Z_core_N) (100 * sx_lo) : ℕ) : ℝ) / 10 ^ 6 := by
    have h1 : (1 + 0.55 * δ) * Z_core_R ≤ (1 + 0.55 * ((c : ℝ) / (sx_lo : ℝ))) * ((Z_core_N : ℝ) / 10 ^ 6) := by
      have hfa : 1 + 0.55 * δ ≤ 1 + 0.55 * ((c : ℝ) / (sx_lo : ℝ)) := by linarith only [hδ_hi]
      have hzn : 0 ≤ (Z_core_N : ℝ) / 10 ^ 6 := by positivity
      calc (1 + 0.55 * δ) * Z_core_R ≤ (1 + 0.55 * δ) * ((Z_core_N : ℝ) / 10 ^ 6) :=
            mul_le_mul_of_nonneg_left hZcore_le (by positivity)
        _ ≤ (1 + 0.55 * ((c : ℝ) / (sx_lo : ℝ))) * ((Z_core_N : ℝ) / 10 ^ 6) :=
            mul_le_mul_of_nonneg_right hfa hzn
    have hcd := hceil (55 * c * Z_core_N) (100 * sx_lo) (by positivity)
    push_cast at hcd ⊢
    have hcd' : ((55 * (c : ℝ) * (Z_core_N : ℝ)) / (100 * (sx_lo : ℝ))) / 10 ^ 6 ≤
        (ceilDiv (55 * c * Z_core_N) (100 * sx_lo) : ℝ) / 10 ^ 6 := div_le_div_of_nonneg_right hcd (by norm_num)
    linarith only [h1, hcd', show (1 + 0.55 * ((c : ℝ) / (sx_lo : ℝ))) * ((Z_core_N : ℝ) / 10 ^ 6) =
        (Z_core_N : ℝ) / 10 ^ 6 + ((55 * (c : ℝ) * (Z_core_N : ℝ)) / (100 * (sx_lo : ℝ))) / 10 ^ 6 by ring]
  have hextra_le : (50.15 + 7 * Real.log x) / Real.sqrt x ≤ (ceilDiv (50150000 + 7 * logHi xr) sx_lo : ℝ) / 10 ^ 6 := by
    have hlogx : Real.log x ≤ (logHi xr : ℝ) / 10 ^ 6 := by
      have h1 : Real.log x ≤ Real.log (xr : ℝ) := Real.log_le_log (by positivity) hx_xr
      have h2 := (logLo_le_log_le_logHi (n := xr) (by omega)).2
      linarith only [h1, h2]
    have h1 : (50.15 + 7 * Real.log x) / Real.sqrt x ≤ (50.15 + 7 * ((logHi xr : ℝ) / 10 ^ 6)) / (sx_lo : ℝ) := by
      calc (50.15 + 7 * Real.log x) / Real.sqrt x
          ≤ (50.15 + 7 * ((logHi xr : ℝ) / 10 ^ 6)) / Real.sqrt x := by gcongr
        _ ≤ (50.15 + 7 * ((logHi xr : ℝ) / 10 ^ 6)) / (sx_lo : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hsx_lo_pos) hsx_lo_le
    have hcd := hceil (50150000 + 7 * logHi xr) sx_lo hsx_lo_pos
    push_cast at hcd
    have hcd' : ((50150000 + 7 * (logHi xr : ℝ)) / (sx_lo : ℝ)) / 10 ^ 6 ≤
        (ceilDiv (50150000 + 7 * logHi xr) sx_lo : ℝ) / 10 ^ 6 := div_le_div_of_nonneg_right hcd (by norm_num)
    linarith only [h1, hcd', show (50.15 + 7 * ((logHi xr : ℝ) / 10 ^ 6)) / (sx_lo : ℝ) =
        ((50150000 + 7 * (logHi xr : ℝ)) / (sx_lo : ℝ)) / 10 ^ 6 by ring]
  have hsmooth_le : 4 * (1 + 1.2 * δ) ≤ ((4000000 + ceilDiv (4800000 * c) sx_lo : ℕ) : ℝ) / 10 ^ 6 := by
    have h1 : 4 * (1 + 1.2 * δ) ≤ 4 + 4.8 * ((c : ℝ) / (sx_lo : ℝ)) := by linarith only [hδ_hi]
    have hcd := hceil (4800000 * c) sx_lo hsx_lo_pos
    push_cast at hcd ⊢
    have hcd' : ((4800000 * (c : ℝ)) / (sx_lo : ℝ)) / 10 ^ 6 ≤
        (ceilDiv (4800000 * c) sx_lo : ℝ) / 10 ^ 6 := div_le_div_of_nonneg_right hcd (by norm_num)
    linarith only [h1, hcd', show 4 + 4.8 * ((c : ℝ) / (sx_lo : ℝ)) =
        (4000000 : ℝ) / 10 ^ 6 + ((4800000 * (c : ℝ)) / (sx_lo : ℝ)) / 10 ^ 6 by ring]
  have htarget_le : (((sx_lo * 10 ^ 12) / (3361 * logHi xl) : ℕ) : ℝ) / 10 ^ 6 ≤ Real.sqrt x / (3361 * Real.log x) := by
    have hlogxl_hi := (logLo_le_log_le_logHi (n := xl) (by omega)).2
    have hlogxl_pos : 0 < Real.log (xl : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < xl))
    have hlogxl_2 : (2 : ℝ) ≤ Real.log (xl : ℝ) := by
      have : (100 : ℝ) ≤ (xl : ℝ) := by exact_mod_cast (by omega : 100 ≤ xl)
      have h100 : (2 : ℝ) ≤ Real.log 100 := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        have : Real.exp 2 ≤ (3 : ℝ) ^ 2 := by
          rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
          exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 2
        linarith
      exact h100.trans (Real.log_le_log (by norm_num) this)
    have hanti : Real.log x / Real.sqrt x ≤ Real.log (xl : ℝ) / Real.sqrt (xl : ℝ) := by
      simpa only [pow_one] using PrimePowerAP.FourPole.log_pow_div_sqrt_antitone (k := 1) le_rfl (by exact_mod_cast hxl0)
        (by norm_num; exact hlogxl_2) hxl_x
    have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le hlogxl_pos (Real.log_le_log (by exact_mod_cast hxl0) hxl_x)
    have hrec : Real.sqrt (xl : ℝ) / Real.log (xl : ℝ) ≤ Real.sqrt x / Real.log x := by
      rw [div_le_div_iff₀ hlogxl_pos hlogx_pos]
      have h1 := (div_le_div_iff₀ hsx_pos (Real.sqrt_pos.mpr (by exact_mod_cast hxl0))).mp hanti
      linarith only [h1]
    have hdm : (((sx_lo * 10 ^ 12) / (3361 * logHi xl) : ℕ) : ℝ) * ((3361 * logHi xl : ℕ) : ℝ) ≤ ((sx_lo * 10 ^ 12 : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (sx_lo * 10 ^ 12) (3361 * logHi xl)
    have hlogHi_pos : 0 < (logHi xl : ℝ) := by
      have h1 : (0 : ℝ) < (logHi xl : ℝ) / 1000000 := lt_of_lt_of_le hlogxl_pos hlogxl_hi
      linarith only [h1]
    have hstep1 : (((sx_lo * 10 ^ 12) / (3361 * logHi xl) : ℕ) : ℝ) / 10 ^ 6 ≤ (sx_lo : ℝ) / (3361 * ((logHi xl : ℝ) / 10 ^ 6)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      push_cast at hdm; linarith only [hdm]
    have hstep2 : (sx_lo : ℝ) / (3361 * ((logHi xl : ℝ) / 10 ^ 6)) ≤ Real.sqrt (xl : ℝ) / (3361 * Real.log (xl : ℝ)) := by
      calc (sx_lo : ℝ) / (3361 * ((logHi xl : ℝ) / 10 ^ 6))
          ≤ Real.sqrt (xl : ℝ) / (3361 * ((logHi xl : ℝ) / 10 ^ 6)) :=
            div_le_div_of_nonneg_right (isqrt_le_sqrt xl) (by positivity)
        _ ≤ Real.sqrt (xl : ℝ) / (3361 * Real.log (xl : ℝ)) :=
            div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) (by linarith only [hlogxl_hi])
    have hstep3 : Real.sqrt (xl : ℝ) / (3361 * Real.log (xl : ℝ)) ≤ Real.sqrt x / (3361 * Real.log x) := by
      rw [mul_comm 3361 (Real.log (xl : ℝ)), mul_comm 3361 (Real.log x), ← div_div, ← div_div]
      exact div_le_div_of_nonneg_right hrec (by norm_num)
    exact hstep1.trans (hstep2.trans hstep3)
  have herr_R :
      ((Z_core_N + ceilDiv (55 * c * Z_core_N) (100 * sx_lo) : ℕ) : ℝ) / 10 ^ 6 +
      (ceilDiv (50150000 + 7 * logHi xr) sx_lo : ℝ) / 10 ^ 6 +
      ((4000000 + ceilDiv (4800000 * c) sx_lo : ℕ) : ℝ) / 10 ^ 6 ≤
      (((sx_lo * 10 ^ 12) / (3361 * logHi xl) : ℕ) : ℝ) / 10 ^ 6 := by
    have herr_nat : (Z_core_N + ceilDiv (55 * c * Z_core_N) (100 * sx_lo) +
        ceilDiv (50150000 + 7 * logHi xr) sx_lo + (4000000 + ceilDiv (4800000 * c) sx_lo) : ℝ) ≤
        (((sx_lo * 10 ^ 12) / (3361 * logHi xl) : ℕ) : ℝ) := by exact_mod_cast herr_ok
    push_cast at herr_nat ⊢
    linarith only [herr_nat]
  have hcomb_err :
      (1 + 0.55 * δ) * Z_core_R + (50.15 + 7 * Real.log x) / Real.sqrt x + 4 * (1 + 1.2 * δ) ≤
      Real.sqrt x / (3361 * Real.log x) := by
    linarith only [hZtot_le, hextra_le, hsmooth_le, herr_R, htarget_le]
  have hfinal := mul_le_mul_of_nonneg_left hcomb_err hsx_pos.le
  have hsq_eq : Real.sqrt x * (Real.sqrt x / (3361 * Real.log x)) = x / (3361 * Real.log x) := by
    rw [mul_div_assoc', Real.mul_self_sqrt (by positivity)]
  rw [hsq_eq] at hfinal
  exact hmain.trans hfinal

theorem primeHigh (q a n : ℕ) (h3 : 3 ≤ q) (h51 : q ≤ 51) (hp : q.Prime)
    (hc : a.Coprime q) (hn : PrimeGeometry.splitPoint q ≤ n) :
    |(∑ k ∈ (Finset.range (n + 1)).filter (fun k => Nat.mod k q = Nat.mod a q),
        ArithmeticFunction.vonMangoldt k) - (n : ℝ) / q.totient| ≤
      (n : ℝ) / (3361 * Real.log (n : ℝ)) := by
  have hGRH : GRHHyp :=
    fun N _ χ s hre hne => LFunction_ne_zero_of_half_lt_re N χ s hre hne
  rw [PrimePowerAP.FourPole.sum_range_modEq_eq_psiAP]
  have h99 : q ≤ 99 := by omega
  by_cases ht : 110000000000000 ≤ n
  · exact PrimePowerAP.FourPole.tail_bound_of_grh hGRH h3 h99 hc ht
  have ho := hp.odd_of_ne_two (by omega)
  by_cases early : n < 11000000000000
  · have eq : q = 7 := by
      by_contra h
      rw [PrimeGeometry.splitPoint, if_neg h] at hn
      omega
    subst q
    have h7 : 10000000000000 ≤ n := hn
    exact checkedSlabBound hGRH h3 h99 ho hc (by norm_num) h7
      (Nat.le_of_lt early) (by decide +kernel)
  have base : 11000000000000 ≤ n := by omega
  have hs := primeSlabChecks q (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h3, h51⟩, hp⟩)
  by_cases hmid : n ≤ 14708000000000
  · exact checkedSlabBound hGRH h3 h99 ho hc (by norm_num) base hmid hs.1
  · exact checkedSlabBound hGRH h3 h99 ho hc (by norm_num) (by omega) (by omega) hs.2

end AP3361
end
end

section
namespace AP3361

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem primeTables {q : ℕ} (hq : PrimeCyclic.Allowed q) : PrimeTerminal.All q := by
  have listed : ∀ q : Fin 52, PrimeCyclic.Allowed q.val → q.val = 3 ∨ q.val = 5 ∨ q.val = 7 ∨ q.val = 11 ∨ q.val = 13 ∨ q.val = 17 ∨ q.val = 19 ∨ q.val = 23 ∨ q.val = 29 ∨ q.val = 31 ∨ q.val = 37 ∨ q.val = 41 ∨ q.val = 43 ∨ q.val = 47 := by
    decide +kernel
  have list : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨ q = 23 ∨ q = 29 ∨ q = 31 ∨ q = 37 ∨ q = 41 ∨ q = 43 ∨ q = 47 := listed ⟨q, Nat.lt_succ_of_le hq.2.1⟩ hq
  rcases list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Q3Terminal.complete
  · exact Q5Terminal.complete
  · exact Q7Terminal.complete
  · exact Q11Terminal.complete
  · exact Q13Terminal.complete
  · exact Q17Terminal.complete
  · exact Q19Terminal.complete
  · exact Q23Terminal.complete
  · exact Q29Terminal.complete
  · exact Q31Terminal.complete
  · exact Q37Terminal.complete
  · exact Q41Terminal.complete
  · exact Q43Terminal.complete
  · exact Q47Terminal.complete

theorem primeLow (q a n : ℕ) (h3 : 3 ≤ q) (h51 : q ≤ 51) (hp : q.Prime)
    (ha : a < q) (hc : a.Coprime q) (hn : 10^12 ≤ n) (hu : n ≤ PrimeGeometry.splitPoint q) :
    |(∑ k ∈ (Finset.range (n + 1)).filter (fun k => Nat.mod k q = Nat.mod a q),
        ArithmeticFunction.vonMangoldt k) - (n : ℝ) / q.totient| ≤
      (n : ℝ) / (3361 * Real.log (n : ℝ)) :=
  PrimeTerminal.finish ⟨h3, h51, hp⟩ (primeTables ⟨h3, h51, hp⟩) ha hc hn hu

end AP3361
end

namespace AP3361

open PrimePowerAP
open private PrimePowerAP.Mesh.bracket
  from Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.MeshBridge
open private PrimePowerAP.FourPole.sum_range_modEq_eq_psiAP
  PrimePowerAP.FourPole.slab_bound PrimePowerAP.FourPole.tail_bound_of_grh
  from Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.High

theorem power (q a n : ℕ) (hm : q = 9 ∨ q = 25 ∨ q = 27 ∨ q = 49)
    (ha : a < q) (hc : a.Coprime q) (hn : 10^12 ≤ n) :
    |(∑ k ∈ (Finset.range (n+1)).filter (fun k => Nat.mod k q = Nat.mod a q),
      ArithmeticFunction.vonMangoldt k) - (n : ℝ) / q.totient| ≤
      (n : ℝ) / (3361 * Real.log (n : ℝ)) := by
  by_cases ht : threshold q ≤ n
  · have hq : 3 ≤ q ∧ q ≤ 99 ∧ Odd q := by
      rcases hm with rfl | rfl | rfl | rfl <;> decide
    have hGRH : Conjectures.Goldbach.GmUnsmoothPsiApAux.GRHHyp :=
      fun N _ χ s hre hne => LFunction_ne_zero_of_half_lt_re N χ s hre hne
    rw [PrimePowerAP.FourPole.sum_range_modEq_eq_psiAP]
    by_cases hu : 110000000000000 ≤ n
    · exact PrimePowerAP.FourPole.tail_bound_of_grh hGRH hq.1 hq.2.1 hc hu
    · exact PrimePowerAP.FourPole.slab_bound hGRH hq.1 hq.2.1 hq.2.2 hc hm ht (by omega)
  · have ends := Mesh.endpoints hm
    have hk : 0 < Mesh.cellCount q := by
      rcases hm with rfl | rfl | rfl | rfl <;> decide
    obtain ⟨i, hi, hlo, hup⟩ := PrimePowerAP.Mesh.bracket (Mesh.node q) n
      (Mesh.cellCount q) hk (ends.1.trans hn) ((Nat.le_of_not_ge ht).trans ends.2.1)
    have ok : CellCheck.checked q a i := by
      rcases hm with rfl | rfl | rfl | rfl
      · exact Q9Checks.finite_checks a ha hc i hi
      · exact Q25Checks.finite_checks a ha hc i hi
      · exact Q27Checks.finite_checks a ha hc i hi
      · exact Q49Checks.finite_checks a ha hc i hi
    obtain ⟨h₂, lower, upper⟩ := CellCheck.cell hm ha hc (uniform_bounds q hm) ok
    exact FiniteBand.interpolate 3361 (by norm_num) q a _ n _ h₂ hlo hup lower upper

end AP3361

namespace AP3361

open CompositeAP.CellCheck2
open private CompositeAP.CellCheck2.bracket2 from Conjectures.Cuts.Task1e6f865cb896baafce502f88.BridgeAndCheck
open private CompositeAP.FourPole2.slab_bound CompositeAP.FourPole2.tail_bound_of_grh CompositeAP.FourPole2.sum_range_modEq_eq_psiAP from Conjectures.Cuts.Task1e6f865cb896baafce502f88.Analytic

private theorem mixed_cells (q a : ℕ) (hm : CompositeAP.Good q)
    (ha : a < q) (hc : a.Coprime q) (i : ℕ) (hi : i < CompositeAP.cellCount q) :
    CellBound2 q a i := by
  apply cell2 hm ha hc (CompositeAP.uniform_bounds q hm)
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact CompositeAP.Q15Checks.finite_checks a ha hc i hi
  · exact CompositeAP.Q21Checks.finite_checks a ha hc i hi
  · exact CompositeAP.Q33Checks.finite_checks a ha hc i hi
  · exact CompositeAP.Q35Checks.finite_checks a ha hc i hi
  · exact CompositeAP.Q39Checks.finite_checks a ha hc i hi
  · exact CompositeAP.Q45Checks.finite_checks a ha hc i hi
  · exact CompositeAP.Q51Checks.finite_checks a ha hc i hi

/-- The endpoint tests and both analytic estimates already use the constant 3361. -/
theorem mixed (q a n : ℕ) (hm : CompositeAP.Good q)
    (ha : a < q) (hc : a.Coprime q) (hn : 10 ^ 12 ≤ n) :
    |(∑ k ∈ (Finset.range (n + 1)).filter (fun k => Nat.mod k q = Nat.mod a q),
        ArithmeticFunction.vonMangoldt k) - (n : ℝ) / q.totient| ≤
      (n : ℝ) / (3361 * Real.log (n : ℝ)) := by
  by_cases ht : CompositeAP.threshold q ≤ n
  · have hg : Conjectures.Goldbach.GmUnsmoothPsiApAux.GRHHyp :=
      fun N _ χ s hre hne => LFunction_ne_zero_of_half_lt_re N χ s hre hne
    have hq : 3 ≤ q ∧ q ≤ 99 ∧ Odd q := by
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [CompositeAP.FourPole2.sum_range_modEq_eq_psiAP]
    by_cases htail : 110000000000000 ≤ n
    · exact CompositeAP.FourPole2.tail_bound_of_grh hg hq.1 hq.2.1 hc htail
    · exact CompositeAP.FourPole2.slab_bound hg hq.1 hq.2.1 hq.2.2 hc hm ht (by omega)
  · have ends := CompositeAP.endpoints hm
    have hk : 0 < CompositeAP.cellCount q := by
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    obtain ⟨i, hi, lo, up⟩ := CompositeAP.CellCheck2.bracket2 (CompositeAP.node q) n
      (CompositeAP.cellCount q) hk (ends.1.trans hn) ((lt_of_not_ge ht).le.trans ends.2.1)
    obtain ⟨h2, lower, upper⟩ := mixed_cells q a hm ha hc i hi
    exact PrimePowerAP.FiniteBand.interpolate 3361 (by norm_num) q a _ n _ h2 lo up lower upper

end AP3361

namespace AP3361

theorem assemble
    (prime : ∀ q a n : ℕ, 3 ≤ q → q ≤ 51 → Odd q → q.Prime → a < q → a.Coprime q →
      10 ^ 12 ≤ n →
      |(∑ k ∈ Finset.range (n + 1) with k % q = a % q, ArithmeticFunction.vonMangoldt k) -
        (n : ℝ) / q.totient| ≤ (n : ℝ) / (3361 * Real.log (n : ℝ)))
    (q a n : ℕ) (h3 : 3 ≤ q) (h52 : q ≤ 52) (ho : Odd q)
    (ha : a < q) (hc : a.Coprime q) (hn : 10 ^ 12 ≤ n) :
    |(∑ k ∈ Finset.range (n + 1) with k % q = a % q, ArithmeticFunction.vonMangoldt k) -
      (n : ℝ) / q.totient| ≤ (n : ℝ) / (3361 * Real.log (n : ℝ)) := by
  have h51 : q ≤ 51 := by
    obtain ⟨k, hk⟩ := ho
    omega
  by_cases hp : q.Prime
  · exact prime q a n h3 h51 ho hp ha hc hn
  by_cases hw : ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ q = p ^ e
  · exact power q a n (PrimePowerAP.modulus_cases h3 h51 ho hp hw) ha hc hn
  · exact mixed q a n (CompositeAP.modulus_cases h3 h51 ho hw) ha hc hn

end AP3361

theorem Conjectures.Cuts.Taska9051c7eb801df007d777fa8 : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (52 : ℕ) → Odd x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3361 : ℝ) * Real.log ↑x3)) := by
  apply AP3361.assemble
  intro q a n h3 h51 _ hp ha hc hn
  by_cases hu : n ≤ AP3361.PrimeGeometry.splitPoint q
  · exact AP3361.primeLow q a n h3 h51 hp ha hc hn hu
  · exact AP3361.primeHigh q a n h3 h51 hp hc (by omega)
