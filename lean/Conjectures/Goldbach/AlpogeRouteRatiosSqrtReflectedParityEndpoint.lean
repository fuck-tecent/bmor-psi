import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtReflectedParityLineInvariance
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtReflectedParityAnalytic
import Conjectures.Goldbach.AlpogeRouteParityArithmeticAllHeights
import Conjectures.Goldbach.AlpogeRouteParityDirichletNormalizedL1

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtReflectedParityEndpoint : (by
  classical
  exact
    let Delta : ℕ → ℂ := fun q => (ArithmeticFunction.moebius q : ℂ) +
      if 2 ∣ q then (ArithmeticFunction.moebius (q/2) : ℂ) else 0
    let A : ℕ → ℂ → ℂ := fun p z =>
      1 - ((1 - (p : ℂ) ^ (-z)) / ((p : ℂ) - 1))^2
    let B : ℕ → ℂ → ℂ := fun p z =>
      (1 - (p : ℂ) ^ (-1+z)) * (1 - (p : ℂ) ^ (-1-z)) / (1 - 1/(p : ℂ))^2
    let E : ℕ → ℂ → ℂ := fun q z =>
      (∏ p ∈ q.primeFactors, B p z) *
      (∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then A p z else 1)
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let line := fun (d x : ℝ) => (((1+d)/2 : ℝ) : ℂ)+(x : ℂ)*Complex.I
    let G := fun s t : ℂ =>
      let z := s+t-1
      let R := Complex.Gamma (s+1/2)*Complex.Gamma (t+1/2)/
        (Complex.Gamma s*Complex.Gamma t*(s+t))
      (Real.pi : ℂ) * R * (riemannZeta z*riemannZeta (1+z)/z) *
        ((Complex.sin ((Real.pi : ℂ)*s))⁻¹ + (Complex.sin ((Real.pi : ℂ)*t))⁻¹) *
        mellin w (s+t+1)
    let S := fun N (z : ℂ) =>
      ∑ q ∈ N.divisors.filter (fun q => 3 ≤ q), Delta q*(q : ℂ)^(-z)*E q z
    let F := fun (N : ℕ) (d : ℝ) (p : ℝ × ℝ) =>
      let s := line d p.1
      let t := line d p.2
      let z := s+t-1
      (N : ℂ)^z*S N z*G s t
    ∀ (N : ℕ), 4000000000000000000 ≤ N → ∀ d : ℝ, 0 < d → d ≤ 1/8 →
      ‖(∫ p : ℝ × ℝ, F N d p)/(((N.totient : ℝ)*(2*Real.pi)^2 : ℝ) : ℂ)‖ ≤ 3/32) := by
  classical
  dsimp only
  intro N hN d hd0 hd1
  have hN2 : 2 ≤ N := by omega
  have hNpos_nat : 0 < N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos_nat
  have hphi_pos : (0 : ℝ) < (N.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hNpos_nat
  have hpi_pos : (0 : ℝ) < (2 * Real.pi) ^ 2 := by positivity
  have hden_pos : (0 : ℝ) < (N.totient : ℝ) * (2 * Real.pi) ^ 2 := mul_pos hphi_pos hpi_pos
  have hInv := Conjectures.Goldbach.AlpogeRouteRatiosSqrtReflectedParityLineInvariance
    N hN2 d hd0 hd1
  have hInv96 := Conjectures.Goldbach.AlpogeRouteRatiosSqrtReflectedParityLineInvariance
    N hN2 (1 / 96 : ℝ) (by norm_num) (by norm_num)
  have hAnalytic := Conjectures.Goldbach.AlpogeRouteRatiosSqrtReflectedParityAnalytic
  have hL1 := Conjectures.Goldbach.AlpogeRouteParityDirichletNormalizedL1 N hN2
  have hAll := Conjectures.Goldbach.AlpogeRouteParityArithmeticAllHeights N
  -- Uniform bound on the arithmetic factor S N z for z.re >= 0
  have hS_bound : ∀ z : ℂ, 0 ≤ z.re →
      ‖∑ q ∈ N.divisors.filter (fun q => 3 ≤ q),
        ((ArithmeticFunction.moebius q : ℂ) +
          if 2 ∣ q then (ArithmeticFunction.moebius (q / 2) : ℂ) else 0) *
        (q : ℂ) ^ (-z) *
        ((∏ p ∈ q.primeFactors,
          (1 - (p : ℂ) ^ (-1 + z)) * (1 - (p : ℂ) ^ (-1 - z)) / (1 - 1 / (p : ℂ)) ^ 2) *
        (∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then
          1 - ((1 - (p : ℂ) ^ (-z)) / ((p : ℂ) - 1)) ^ 2 else 1))‖ ≤
        9000 * (N.totient : ℝ) * ((N : ℝ) ^ (1 / 4 : ℝ) / (N : ℝ)) := by
    intro z hz
    have hA1 := (hAll z hN2 hz).trans (min_le_right _ _)
    have hprod_le :
        (∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
          ((p : ℝ) + 1) / ((p : ℝ) - 1) * min 2 (‖z‖ * Real.log (p : ℝ))) ≤
        (∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
          2 * ((p : ℝ) + 1) / ((p : ℝ) - 1)) := by
      apply Finset.prod_le_prod₀
      · intro p hp
        have hp2 : 2 < p := (Finset.mem_filter.mp hp).2
        have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
        have h1 : 0 ≤ ((p : ℝ) + 1) / ((p : ℝ) - 1) :=
          div_nonneg (by linarith) (by linarith)
        have h2 : 0 ≤ min 2 (‖z‖ * Real.log (p : ℝ)) :=
          le_min (by norm_num) (mul_nonneg (norm_nonneg _) (Real.log_nonneg hp1.le))
        exact mul_nonneg h1 h2
      · intro p hp
        have hp2 : 2 < p := (Finset.mem_filter.mp hp).2
        have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
        have h1 : 0 ≤ ((p : ℝ) + 1) / ((p : ℝ) - 1) :=
          div_nonneg (by linarith) (by linarith)
        calc
          ((p : ℝ) + 1) / ((p : ℝ) - 1) * min 2 (‖z‖ * Real.log (p : ℝ))
              ≤ ((p : ℝ) + 1) / ((p : ℝ) - 1) * 2 :=
                mul_le_mul_of_nonneg_left (min_le_left _ _) h1
          _ = 2 * ((p : ℝ) + 1) / ((p : ℝ) - 1) := by ring
    have hprod_nonneg :
        0 ≤ ∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
          ((p : ℝ) + 1) / ((p : ℝ) - 1) * min 2 (‖z‖ * Real.log (p : ℝ)) := by
      apply Finset.prod_nonneg
      intro p hp
      have hp2 : 2 < p := (Finset.mem_filter.mp hp).2
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
      exact mul_nonneg (div_nonneg (by linarith) (by linarith))
        (le_min (by norm_num) (mul_nonneg (norm_nonneg _) (Real.log_nonneg hp1.le)))
    have hprod2_nonneg :
        0 ≤ ∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
          2 * ((p : ℝ) + 1) / ((p : ℝ) - 1) := le_trans hprod_nonneg hprod_le
    have hcoeff_le :
        18 * (if 4 ∣ N then 2 * min 2 (‖z‖ * Real.log 2) else 1) ≤
          (if 4 ∣ N then (72 : ℝ) else 18) := by
      by_cases h4 : 4 ∣ N
      · simp only [h4, ↓reduceIte]
        have hm : min 2 (‖z‖ * Real.log 2) ≤ 2 := min_le_left _ _
        linarith
      · simp only [h4, ↓reduceIte]
        norm_num
    have hcoeff_nonneg :
        (0 : ℝ) ≤ (if 4 ∣ N then (72 : ℝ) else 18) := by
      split_ifs <;> norm_num
    have hA2 :
        18 + 18 * (if 4 ∣ N then 2 * min 2 (‖z‖ * Real.log 2) else 1) *
          ∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
            ((p : ℝ) + 1) / ((p : ℝ) - 1) * min 2 (‖z‖ * Real.log (p : ℝ)) ≤
        18 + (if 4 ∣ N then (72 : ℝ) else 18) *
          ∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
            2 * ((p : ℝ) + 1) / ((p : ℝ) - 1) := by
      have hm1 :
          18 * (if 4 ∣ N then 2 * min 2 (‖z‖ * Real.log 2) else 1) *
            (∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
              ((p : ℝ) + 1) / ((p : ℝ) - 1) * min 2 (‖z‖ * Real.log (p : ℝ))) ≤
          (if 4 ∣ N then (72 : ℝ) else 18) *
            (∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
              2 * ((p : ℝ) + 1) / ((p : ℝ) - 1)) := by
        calc
          18 * (if 4 ∣ N then 2 * min 2 (‖z‖ * Real.log 2) else 1) *
              (∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
                ((p : ℝ) + 1) / ((p : ℝ) - 1) * min 2 (‖z‖ * Real.log (p : ℝ)))
              ≤ (if 4 ∣ N then (72 : ℝ) else 18) *
                (∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
                  ((p : ℝ) + 1) / ((p : ℝ) - 1) * min 2 (‖z‖ * Real.log (p : ℝ))) :=
            mul_le_mul_of_nonneg_right hcoeff_le hprod_nonneg
          _ ≤ (if 4 ∣ N then (72 : ℝ) else 18) *
                (∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
                  2 * ((p : ℝ) + 1) / ((p : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left hprod_le hcoeff_nonneg
      linarith
    have hL1' :
        18 + (if 4 ∣ N then (72 : ℝ) else 18) *
          ∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
            2 * ((p : ℝ) + 1) / ((p : ℝ) - 1) ≤
        9000 * (N.totient : ℝ) * ((N : ℝ) ^ (1 / 4 : ℝ) / (N : ℝ)) := by
      have hL1_clean :
          ((N : ℝ) / (N.totient : ℝ)) *
            (18 + (if 4 ∣ N then (72 : ℝ) else 18) *
              ∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
                2 * ((p : ℝ) + 1) / ((p : ℝ) - 1)) ≤
          9000 * (N : ℝ) ^ (1 / 4 : ℝ) := by
        convert hL1 using 2
      have hmul := mul_le_mul_of_nonneg_left hL1_clean
        (div_nonneg hphi_pos.le hNpos.le)
      have hcancel :
          ((N.totient : ℝ) / (N : ℝ)) * ((N : ℝ) / (N.totient : ℝ)) = 1 := by
        field_simp
      calc
        18 + (if 4 ∣ N then (72 : ℝ) else 18) *
            ∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
              2 * ((p : ℝ) + 1) / ((p : ℝ) - 1)
            = ((N.totient : ℝ) / (N : ℝ)) *
                (((N : ℝ) / (N.totient : ℝ)) *
                  (18 + (if 4 ∣ N then (72 : ℝ) else 18) *
                    ∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
                      2 * ((p : ℝ) + 1) / ((p : ℝ) - 1))) := by
              rw [← mul_assoc, hcancel, one_mul]
        _ ≤ ((N.totient : ℝ) / (N : ℝ)) * (9000 * (N : ℝ) ^ (1 / 4 : ℝ)) := hmul
        _ = 9000 * (N.totient : ℝ) * ((N : ℝ) ^ (1 / 4 : ℝ) / (N : ℝ)) := by ring
    exact hA1.trans (hA2.trans hL1')
  -- Constant C for the pointwise bound on F N (1/96)
  set C : ℝ := (N : ℝ) ^ (1 / 96 : ℝ) *
    (9000 * (N.totient : ℝ) * ((N : ℝ) ^ (1 / 4 : ℝ) / (N : ℝ)))
  have hC_nonneg : 0 ≤ C := by positivity
  -- Define g for the analytic part
  let sinc : ℝ → ℝ := fun x =>
    if x = 1 then 1 else Real.sin (Real.pi * (x - 1)) / (Real.pi * (x - 1))
  let w : ℝ → ℂ := fun x => ((Real.exp (20 * (1 - x)) * (sinc x) ^ 2 : ℝ) : ℂ)
  let line := fun (d x : ℝ) => (((1 + d) / 2 : ℝ) : ℂ) + (x : ℂ) * Complex.I
  let G := fun s t : ℂ =>
    let z := s + t - 1
    let R := Complex.Gamma (s + 1 / 2) * Complex.Gamma (t + 1 / 2) /
      (Complex.Gamma s * Complex.Gamma t * (s + t))
    (Real.pi : ℂ) * R * (riemannZeta z * riemannZeta (1 + z) / z) *
      ((Complex.sin ((Real.pi : ℂ) * s))⁻¹ + (Complex.sin ((Real.pi : ℂ) * t))⁻¹) *
      mellin w (s + t + 1)
  let g : ℝ × ℝ → ℂ := fun p => G (line (1 / 96) p.1) (line (1 / 96) p.2)
  have hg_int : MeasureTheory.Integrable g := by
    convert hAnalytic.1 using 1
  have hg_bound : (∫ p : ℝ × ℝ, ‖g p‖) / (2 * Real.pi) ^ 2 ≤ 570000000 := by
    convert hAnalytic.2 using 2
  -- Pointwise norm bound on the line d = 1/96
  have hpt : ∀ p : ℝ × ℝ,
      ‖(N : ℂ) ^ (line (1 / 96) p.1 + line (1 / 96) p.2 - 1) *
        (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q),
          ((ArithmeticFunction.moebius q : ℂ) +
            if 2 ∣ q then (ArithmeticFunction.moebius (q / 2) : ℂ) else 0) *
          (q : ℂ) ^ (-(line (1 / 96) p.1 + line (1 / 96) p.2 - 1)) *
          ((∏ p_1 ∈ q.primeFactors,
            (1 - (p_1 : ℂ) ^ (-1 + (line (1 / 96) p.1 + line (1 / 96) p.2 - 1))) *
            (1 - (p_1 : ℂ) ^ (-1 - (line (1 / 96) p.1 + line (1 / 96) p.2 - 1))) /
            (1 - 1 / (p_1 : ℂ)) ^ 2) *
          (∏' p_1 : ℕ, if Nat.Prime p_1 ∧ ¬ p_1 ∣ q then
            1 - ((1 - (p_1 : ℂ) ^ (-(line (1 / 96) p.1 + line (1 / 96) p.2 - 1))) /
              ((p_1 : ℂ) - 1)) ^ 2 else 1))) *
        g p‖ ≤ C * ‖g p‖ := by
    intro p
    set z : ℂ := line (1 / 96) p.1 + line (1 / 96) p.2 - 1
    have hzre : z.re = 1 / 96 := by
      simp only [z, line, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.one_re]
      norm_num
    have hNz : ‖(N : ℂ) ^ z‖ = (N : ℝ) ^ (1 / 96 : ℝ) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNpos, hzre]
    have hSz := hS_bound z (by linarith)
    rw [norm_mul, norm_mul, hNz]
    have h1 : (N : ℝ) ^ (1 / 96 : ℝ) *
        ‖∑ q ∈ N.divisors.filter (fun q => 3 ≤ q),
          ((ArithmeticFunction.moebius q : ℂ) +
            if 2 ∣ q then (ArithmeticFunction.moebius (q / 2) : ℂ) else 0) *
          (q : ℂ) ^ (-z) *
          ((∏ p_1 ∈ q.primeFactors,
            (1 - (p_1 : ℂ) ^ (-1 + z)) * (1 - (p_1 : ℂ) ^ (-1 - z)) /
            (1 - 1 / (p_1 : ℂ)) ^ 2) *
          (∏' p_1 : ℕ, if Nat.Prime p_1 ∧ ¬ p_1 ∣ q then
            1 - ((1 - (p_1 : ℂ) ^ (-z)) / ((p_1 : ℂ) - 1)) ^ 2 else 1))‖ ≤ C := by
      dsimp only [C]
      exact mul_le_mul_of_nonneg_left hSz (Real.rpow_nonneg hNpos.le _)
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  -- Rewrite the integral via line invariance and apply integral norm bound
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
  rw [hInv.2]
  have hint_norm :
      ‖∫ p : ℝ × ℝ,
        (N : ℂ) ^ (line (1 / 96) p.1 + line (1 / 96) p.2 - 1) *
        (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q),
          ((ArithmeticFunction.moebius q : ℂ) +
            if 2 ∣ q then (ArithmeticFunction.moebius (q / 2) : ℂ) else 0) *
          (q : ℂ) ^ (-(line (1 / 96) p.1 + line (1 / 96) p.2 - 1)) *
          ((∏ p_1 ∈ q.primeFactors,
            (1 - (p_1 : ℂ) ^ (-1 + (line (1 / 96) p.1 + line (1 / 96) p.2 - 1))) *
            (1 - (p_1 : ℂ) ^ (-1 - (line (1 / 96) p.1 + line (1 / 96) p.2 - 1))) /
            (1 - 1 / (p_1 : ℂ)) ^ 2) *
          (∏' p_1 : ℕ, if Nat.Prime p_1 ∧ ¬ p_1 ∣ q then
            1 - ((1 - (p_1 : ℂ) ^ (-(line (1 / 96) p.1 + line (1 / 96) p.2 - 1))) /
              ((p_1 : ℂ) - 1)) ^ 2 else 1))) *
        g p‖ ≤ C * ∫ p : ℝ × ℝ, ‖g p‖ := by
    calc
      ‖∫ p : ℝ × ℝ, _‖ ≤ ∫ p : ℝ × ℝ, ‖_‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ p : ℝ × ℝ, C * ‖g p‖ :=
        MeasureTheory.integral_mono hInv96.1.norm (hg_int.norm.const_mul C) hpt
      _ = C * ∫ p : ℝ × ℝ, ‖g p‖ :=
        MeasureTheory.integral_const_mul C (fun p => ‖g p‖)
  -- Final numeric bound: 5130000000000 / N^(71/96) <= 3/32
  have hpow_N : (54720000000000 : ℝ) ≤ (N : ℝ) ^ (71 / 96 : ℝ) := by
    have hstep1 : (54720000000000 : ℝ) ^ (96 : ℕ) ≤ (10 : ℝ) ^ (1320 : ℕ) := by
      have hbase : (54720000000000 : ℝ) ≤ 55 * (10 : ℝ) ^ (12 : ℕ) := by norm_num
      have h4 : (55 * (10 : ℝ) ^ (12 : ℕ)) ^ (4 : ℕ) ≤ (10 : ℝ) ^ (55 : ℕ) := by norm_num
      calc
        (54720000000000 : ℝ) ^ (96 : ℕ)
            ≤ (55 * (10 : ℝ) ^ (12 : ℕ)) ^ (96 : ℕ) := by gcongr
        _ = ((55 * (10 : ℝ) ^ (12 : ℕ)) ^ (4 : ℕ)) ^ (24 : ℕ) := by
            rw [← pow_mul]
        _ ≤ ((10 : ℝ) ^ (55 : ℕ)) ^ (24 : ℕ) := by gcongr
        _ = (10 : ℝ) ^ (1320 : ℕ) := by rw [← pow_mul]
    have hstep2 : (10 : ℝ) ^ (1320 : ℕ) ≤ (4000000000000000000 : ℝ) ^ (71 : ℕ) := by
      have h45 : (10 : ℝ) ^ (3 : ℕ) ≤ (4 : ℝ) ^ (5 : ℕ) := by norm_num
      have h4p : (10 : ℝ) ^ (42 : ℕ) ≤ (4 : ℝ) ^ (71 : ℕ) := by
        calc
          (10 : ℝ) ^ (42 : ℕ) = ((10 : ℝ) ^ (3 : ℕ)) ^ (14 : ℕ) * 1 := by
            rw [← pow_mul, mul_one]
          _ ≤ ((4 : ℝ) ^ (5 : ℕ)) ^ (14 : ℕ) * 4 := by gcongr; norm_num
          _ = (4 : ℝ) ^ (71 : ℕ) := by rw [← pow_mul, ← pow_succ]
      calc
        (10 : ℝ) ^ (1320 : ℕ)
            = (10 : ℝ) ^ (42 : ℕ) * ((10 : ℝ) ^ (18 : ℕ)) ^ (71 : ℕ) := by
              rw [← pow_mul, ← pow_add]
        _ ≤ (4 : ℝ) ^ (71 : ℕ) * ((10 : ℝ) ^ (18 : ℕ)) ^ (71 : ℕ) := by gcongr
        _ = (4 * (10 : ℝ) ^ (18 : ℕ)) ^ (71 : ℕ) := by rw [← mul_pow]
        _ = (4000000000000000000 : ℝ) ^ (71 : ℕ) := by norm_num
    have hreal1 : (54720000000000 : ℝ) ^ (96 : ℕ) ≤ (4000000000000000000 : ℝ) ^ (71 : ℕ) :=
      hstep1.trans hstep2
    have hreal2 : (4000000000000000000 : ℝ) ^ (71 : ℕ) ≤ (N : ℝ) ^ (71 : ℕ) := by
      gcongr
      exact_mod_cast hN
    have hreal3 : (54720000000000 : ℝ) ^ (96 : ℝ) ≤ (N : ℝ) ^ (71 : ℝ) := by
      have h96 : ((96 : ℕ) : ℝ) = (96 : ℝ) := by norm_num
      have h71 : ((71 : ℕ) : ℝ) = (71 : ℝ) := by norm_num
      rw [← h96, ← h71, Real.rpow_natCast, Real.rpow_natCast]
      exact hreal1.trans hreal2
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hreal3 (by norm_num : (0 : ℝ) ≤ 1 / 96)
    rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul hNpos.le] at hrpow
    have h1 : (96 : ℝ) * (1 / 96) = 1 := by norm_num
    have h2 : (71 : ℝ) * (1 / 96) = 71 / 96 := by norm_num
    rw [h1, h2, Real.rpow_one] at hrpow
    exact hrpow
  have hN_split :
      (N : ℝ) ^ (1 / 96 : ℝ) * ((N : ℝ) ^ (1 / 4 : ℝ) / (N : ℝ)) =
        1 / (N : ℝ) ^ (71 / 96 : ℝ) := by
    have h71_pos : (0 : ℝ) < (N : ℝ) ^ (71 / 96 : ℝ) := Real.rpow_pos_of_pos hNpos _
    rw [eq_div_iff h71_pos.ne']
    have hprod :
        (N : ℝ) ^ (1 / 96 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (71 / 96 : ℝ) = (N : ℝ) := by
      rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
      have hexp : (1 / 96 : ℝ) + 1 / 4 + 71 / 96 = 1 := by norm_num
      rw [hexp, Real.rpow_one]
    calc
      (N : ℝ) ^ (1 / 96 : ℝ) * ((N : ℝ) ^ (1 / 4 : ℝ) / (N : ℝ)) * (N : ℝ) ^ (71 / 96 : ℝ)
          = ((N : ℝ) ^ (1 / 96 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (71 / 96 : ℝ)) / (N : ℝ) := by
            ring
      _ = (N : ℝ) / (N : ℝ) := by rw [hprod]
      _ = 1 := div_self hNpos.ne'
  have hnum : 9000 * ((N : ℝ) ^ (1 / 96 : ℝ) * ((N : ℝ) ^ (1 / 4 : ℝ) / (N : ℝ))) * 570000000 ≤ 3 / 32 := by
    rw [hN_split]
    have h71_pos : (0 : ℝ) < (N : ℝ) ^ (71 / 96 : ℝ) := Real.rpow_pos_of_pos hNpos _
    rw [show 9000 * (1 / (N : ℝ) ^ (71 / 96 : ℝ)) * 570000000 =
        5130000000000 / (N : ℝ) ^ (71 / 96 : ℝ) by ring]
    rw [div_le_iff₀ h71_pos]
    linarith
  calc
    ‖∫ p : ℝ × ℝ, _‖ / ((N.totient : ℝ) * (2 * Real.pi) ^ 2)
        ≤ (C * ∫ p : ℝ × ℝ, ‖g p‖) / ((N.totient : ℝ) * (2 * Real.pi) ^ 2) :=
          div_le_div_of_nonneg_right hint_norm hden_pos.le
    _ = 9000 * ((N : ℝ) ^ (1 / 96 : ℝ) * ((N : ℝ) ^ (1 / 4 : ℝ) / (N : ℝ))) *
          ((∫ p : ℝ × ℝ, ‖g p‖) / (2 * Real.pi) ^ 2) := by
          dsimp only [C]
          field_simp [hphi_pos.ne', hpi_pos.ne']
    _ ≤ 9000 * ((N : ℝ) ^ (1 / 96 : ℝ) * ((N : ℝ) ^ (1 / 4 : ℝ) / (N : ℝ))) * 570000000 := by
          apply mul_le_mul_of_nonneg_left hg_bound
          positivity
    _ ≤ 3 / 32 := hnum
