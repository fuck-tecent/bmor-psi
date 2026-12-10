import Mathlib
import Conjectures.Goldbach.KcOmegaAlmostAllShort.Defs
import Conjectures.Goldbach.KcOmegaAlmostAllShort.ShortMinorArcs
import Conjectures.Goldbach.KcOmegaAlmostAllShort.MajorArcsAndModelA
import Conjectures.Goldbach.KcOmegaAlmostAllShort.MajorArcsAndModelB
import Conjectures.Goldbach.KcOmegaAlmostAllShort.MajorArcsAndModelC

namespace KcAAS

namespace MAM
noncomputable section

open Finset Filter MeasureTheory
open scoped BigOperators Interval Classical


lemma single_block_error_bound
    (C_ap : ℝ) (hCap : 0 < C_ap)
    (hgrh : ∀ q a M : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ M →
      |(∑ k ∈ (range (M + 1)).filter (fun k => k % q = a % q), Λ k) - (M : ℝ) / (φ q : ℝ)| ≤
        C_ap * Real.sqrt (M : ℝ) * (lg (2 * (q : ℝ) * (M : ℝ))) ^ 2)
    (C_sing : ℝ) (hCsing : 0 < C_sing)
    (hsing : ∀ (N e : ℕ) (Q Y : ℝ), 1 ≤ N → 1 ≤ e → 1 ≤ Q → 2 ≤ Y →
      (∀ d : ℕ, 1 ≤ d → ‖BdTerm d e N‖ ≤ 1) ∧
      Summable (fun d : ℕ => ‖BdTerm d e N‖) ∧
      (∑' d : ℕ, BdTerm d e N) = ((Sstar N * rN N e : ℝ) : ℂ) ∧
      (∑ e' ∈ Icc 1 ⌊Y⌋₊, (1 / (e' : ℝ)) * (∑' d : ℕ, if Q < (d : ℝ) then ‖BdTerm d e' N‖ else 0)) ≤
        C_sing * Q ^ (-(1 / 2 : ℝ)) * lg Y * (5 : ℝ) ^ (N.primeFactors.card))
    (w : Statistic) {M1 M2 U V X' : ℝ} (hM1 : 1 ≤ M1) (hU : 2 * M1 + 1000 * M2 + 12 ≤ U)
    (hV : U + M1 + 4 ≤ V)
    {X N0 N H0 : ℕ} (hX16 : 16 ≤ X) (hXN0 : X ≤ N0) (hN02X : N0 ≤ 2 * X)
    (hXN : X ≤ N) (hN2X : N ≤ 2 * X) (hX'100 : 100 ≤ X') (hX'X : X' ≤ (X : ℝ))
    (hL100 : 100 ≤ lg (X : ℝ)) (hL' : lg (X : ℝ) / 2 ≤ lg X')
    (hH0X' : (H0 : ℝ) ≤ X' / 4) (hH03 : (H0 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 3))
    (hdiff : |(N : ℝ) - (N0 : ℝ)| ≤ (H0 : ℝ))
    (hord : (5 : ℝ) ^ (N.primeFactors.card) ≤ (lg (X : ℝ)) ^ (500 * M2))
    (hQy : (lg (X : ℝ)) ^ U < rexp (Real.sqrt (lg (X : ℝ))))
    (hY2 : 2 ≤ (X : ℝ) / rexp (Real.sqrt (lg (X : ℝ))))
    (hdisj : 2 * ((lg X') ^ V / X') < 1 / ((lg X') ^ U) ^ 2)
    (hminor : ‖(∑' n : ℤ, fBlock X' n * gFun w X' (rexp (Real.sqrt (lg (X : ℝ)))) N0 ((N : ℤ) - n)) -
        (∫ ϑ in Mset X' U V ∩ Set.Ico 0 1, expSum (fBlock X') ϑ * expSum (gFun w X' (rexp (Real.sqrt (lg (X : ℝ)))) N0) ϑ *
          cexp (-2 * (Real.pi : ℂ) * Complex.I * ((N : ℤ) : ℂ) * (ϑ : ℂ)))‖ ≤ (X : ℝ) / (lg (X : ℝ)) ^ M1)
    (hasymp1 : (2000 * (C_ap * (U + 3) ^ 2 + 10)) * (lg (X : ℝ)) ^ (3 * U + 2 * V + 3 + M1) ≤ Real.sqrt (X : ℝ))
    (hasymp2 : (20000 * (C_ap * (U + 3) ^ 2 + 20)) * (lg (X : ℝ)) ^ (3 * U + 2 * V + 4 + M1) ≤ Real.sqrt (rexp (Real.sqrt (lg (X : ℝ)))))
    (hasymp3 : 3 * (2 : ℝ) ^ (V - U) ≤ (lg (X : ℝ)) ^ (3 : ℝ))
    (hasymp4 : 2 * C_sing * (2 : ℝ) ^ (U / 2) ≤ (lg (X : ℝ)) ^ (5 : ℝ))
    (hasymp5 : 600 * (lg (X : ℝ)) ^ (M1 + 3) ≤ (X : ℝ) ^ ((2 : ℝ) / 3)) :
    |(∑ p ∈ (Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊).filter (fun p => Nat.Prime p ∧ p + 2 ≤ N ∧ rexp (Real.sqrt (lg (X : ℝ))) < (maxPrimeFac (N - p) : ℝ)),
        evalStat w (N - p)) -
      Sstar N * (∑ n ∈ (Icc 2 (N - 2)).filter (fun n => N - n ∈ Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊ ∧ rexp (Real.sqrt (lg (X : ℝ))) < (maxPrimeFac n : ℝ)),
        rN N n * evalStat w n / lg ((N - n : ℕ) : ℝ))| ≤ 6 * (X : ℝ) / (lg (X : ℝ)) ^ M1 := by
  set L := lg (X : ℝ); set L' := lg X'; set y := rexp (Real.sqrt L)
  set Q := L' ^ U; set δ := L' ^ V / X'
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN0pos : (0 : ℝ) < (N0 : ℝ) := by exact_mod_cast (show 0 < N0 by omega)
  have hLpos : 0 < L := by linarith
  have hL'le : L' ≤ L := Real.log_le_log (by linarith) hX'X
  have hL'1 : 1 ≤ L' := by linarith
  have hM2nn : 0 ≤ M2 := by
    by_contra hlt; push Not at hlt
    have hL500 : L ^ (500 * M2) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
    have h5 : (1 : ℝ) ≤ (5 : ℝ) ^ N.primeFactors.card := one_le_pow₀ (by norm_num)
    linarith
  have hUpos : 0 ≤ U := by linarith
  have hVpos : 0 ≤ V := by linarith
  have hQ1 : 1 ≤ Q := Real.one_le_rpow hL'1 hUpos
  have hQle : Q ≤ L ^ U := Real.rpow_le_rpow (by linarith) hL'le hUpos
  have hQy' : Q < y := lt_of_le_of_lt hQle hQy
  have hδ0 : 0 < δ := div_pos (Real.rpow_pos_of_pos (by linarith) V) (by linarith)
  have hy10 : 10 ≤ y := by
    have hsq : 10 ≤ Real.sqrt L := by rw [Real.le_sqrt (by norm_num) hLpos.le]; linarith
    dsimp only [y]; linarith [Real.add_one_le_exp (Real.sqrt L)]
  have hy1 : 1 ≤ Real.sqrt y := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hY2' : 2 ≤ (N0 : ℝ) / y := hY2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hXN0) (by positivity))
  have hlg2 : lg 2 ≤ 1 := by dsimp only [lg]; rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
  have hlg2X : lg (2 * (X : ℝ)) ≤ 2 * L := by dsimp only [L, lg]; rw [Real.log_mul (by norm_num) hXpos.ne']; linarith
  have hlg2X' : lg (2 * X') ≤ 2 * L := (Real.log_le_log (by linarith) (by linarith)).trans hlg2X
  have hlgN0 : lg (N0 : ℝ) ≤ 2 * L := (Real.log_le_log hN0pos (by exact_mod_cast hN02X)).trans hlg2X
  have hlgL : lg L ≤ L := by linarith [Real.log_le_sub_one_of_pos hLpos]
  have hlg4LUX : lg (4 * L ^ U * (X : ℝ)) ≤ (U + 3) * L := by
    have h2 : lg (4 * L ^ U * (X : ℝ)) = lg 4 + U * lg L + L := by
      dsimp only [L, lg]
      rw [Real.log_mul (by positivity) hXpos.ne', Real.log_mul (by norm_num) (by positivity), Real.log_rpow hLpos]
    have h4 : lg 4 ≤ 2 * L := by
      dsimp only [lg]; rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; linarith
    nlinarith
  have hlg4QX' : lg (4 * Q * X') ≤ (U + 3) * L :=
    (Real.log_le_log (by positivity) (mul_le_mul (mul_le_mul_of_nonneg_left hQle (by norm_num)) hX'X (by linarith) (by positivity))).trans hlg4LUX
  have hlg2QN0 : lg (2 * Q * (N0 : ℝ)) ≤ (U + 3) * L := by
    have hN0R : (N0 : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hN02X
    have hle1 : 2 * Q * (N0 : ℝ) ≤ 4 * L ^ U * (X : ℝ) := by
      calc 2 * Q * (N0 : ℝ) ≤ 2 * L ^ U * (2 * (X : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hQle zero_le_two) hN0R hN0pos.le (by positivity)
        _ = 4 * L ^ U * (X : ℝ) := by ring
    exact (Real.log_le_log (by positivity) hle1).trans hlg4LUX
  have hba := block_step_a w (y := y) hX'100 hH0X' hdiff
  have hbc := block_step_c C_ap hCap hgrh C_sing hsing w hX'100 hy10 hQ1 hQy' hδ0 hdisj (N0 := N0) (N := N) (by omega) (by omega) hY2'
  have hbd := block_step_d C_ap hCap hgrh w hX'100 hy10 (N0 := N0) (N := N) (by omega) (by omega) hH0X' hdiff
  have hsq2X' : Real.sqrt (2 * X') ≤ 2 * Real.sqrt (X : ℝ) := by
    rw [Real.sqrt_mul (by norm_num)]
    exact mul_le_mul (by rw [Real.sqrt_le_left (by norm_num)]; norm_num) (Real.sqrt_le_sqrt hX'X) (Real.sqrt_nonneg _) (by norm_num)
  have hX3_le_X2 : (X : ℝ) ^ ((1 : ℝ) / 3) ≤ Real.sqrt (X : ℝ) := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ X by omega)) (by norm_num)
  have hEa : Real.sqrt (2 * X') * (2 * lg (2 * X') + 1) * lg (2 * X') + 4 * (H0 : ℝ) ≤ (X : ℝ) / L ^ M1 := by
    have h1 : Real.sqrt (2 * X') * (2 * lg (2 * X') + 1) * lg (2 * X') ≤ 20 * L ^ 2 * Real.sqrt (X : ℝ) := by
      have h0 : 0 ≤ lg (2 * X') := Real.log_nonneg (by linarith only [hX'100])
      have ha : 2 * lg (2 * X') + 1 ≤ 5 * L := by linarith only [hlg2X', hL100]
      have hb : (2 * lg (2 * X') + 1) * lg (2 * X') ≤ (5 * L) * (2 * L) := mul_le_mul ha hlg2X' h0 (by linarith only [hL100])
      have hc := mul_le_mul hsq2X' hb (by positivity) (by positivity)
      linarith only [hc]
    have hLpow : (20 * L ^ 2 + 4) * L ^ M1 ≤ Real.sqrt (X : ℝ) := by
      have hL2 : L ^ (2 : ℝ) = L ^ 2 := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h1' : (20 * L ^ 2 + 4) * L ^ M1 ≤ 24 * L ^ (M1 + 2) := by
        rw [Real.rpow_add hLpos, hL2]
        have h24 : 20 * L ^ 2 + 4 ≤ 24 * L ^ 2 := by nlinarith only [hL100]
        have hmul := mul_le_mul_of_nonneg_right h24 (Real.rpow_nonneg hLpos.le M1)
        linarith only [hmul]
      have h2' : L ^ (M1 + 2) ≤ L ^ (3 * U + 2 * V + 3 + M1) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hL100]) (by linarith only [hUpos, hVpos])
      have h3' : (24 : ℝ) ≤ 2000 * (C_ap * (U + 3) ^ 2 + 10) := by nlinarith only [hCap, sq_nonneg (U + 3)]
      exact h1'.trans ((mul_le_mul h3' h2' (by positivity) (by positivity)).trans hasymp1)
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hLpos M1)]
    have hmul : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hXpos.le
    have hsum : Real.sqrt (2 * X') * (2 * lg (2 * X') + 1) * lg (2 * X') + 4 * (H0 : ℝ) ≤
        (20 * L ^ 2 + 4) * Real.sqrt (X : ℝ) := by linarith only [h1, hH03, hX3_le_X2]
    have hprod := mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hLpos.le M1)
    have hprod2 := mul_le_mul_of_nonneg_right hLpow (Real.sqrt_nonneg (X : ℝ))
    linarith only [hprod, hprod2, hmul]
  have hEc1 := single_block_c1_bound C_ap hCap hUpos hVpos hX16 hXN0 hN02X hX'100 hX'X hL100 hL' hasymp1 hasymp2
  have hEc2 : (2 * Q / (Real.pi * δ)) * (lg (N0 : ℝ) + 1) ≤ (X : ℝ) / L ^ M1 := by
    have heq : (2 * Q / (Real.pi * δ)) * (lg (N0 : ℝ) + 1) = (2 / Real.pi) * X' * L' ^ (U - V) * (lg (N0 : ℝ) + 1) := by
      dsimp only [Q, δ]; rw [Real.rpow_sub (by linarith only [hL'1])]
      field_simp [Real.pi_ne_zero, show X' ≠ 0 by linarith only [hX'100], (Real.rpow_pos_of_pos (by linarith only [hL'1] : 0 < L') V).ne']
    rw [heq]
    have hpi : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr (by linarith only [Real.pi_gt_three])
    have hL'pow : L' ^ (U - V) ≤ (2 : ℝ) ^ (V - U) * L ^ (U - V) := by
      have h1 : L' ^ (U - V) ≤ (L / 2) ^ (U - V) := by
        rw [Real.rpow_le_rpow_iff_of_neg (by linarith only [hL'1]) (by linarith only [hL100]) (by linarith only [hM1, hV])]; exact hL'
      refine h1.trans_eq ?_
      rw [Real.div_rpow hLpos.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_sub, mul_comm]
    have h3L : lg (N0 : ℝ) + 1 ≤ 3 * L := by linarith only [hlgN0, hL100]
    have hL_pow : (3 * (2 : ℝ) ^ (V - U)) * L ^ (U - V + 1) ≤ L ^ (-M1) := by
      have h1 : L ^ (U - V + 1) ≤ L ^ (-M1 - 3) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hL100]) (by linarith only [hV])
      have h2 : L ^ (-M1) = L ^ (3 : ℝ) * L ^ (-M1 - 3) := by rw [← Real.rpow_add hLpos]; congr 1; ring
      rw [h2]; exact mul_le_mul hasymp3 h1 (by positivity) (by positivity)
    calc (2 / Real.pi) * X' * L' ^ (U - V) * (lg (N0 : ℝ) + 1)
        ≤ 1 * (X : ℝ) * ((2 : ℝ) ^ (V - U) * L ^ (U - V)) * (3 * L) := by
          have hlg0 : 0 ≤ lg (N0 : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N0 by omega))
          have ha : (2 / Real.pi) * X' ≤ 1 * (X : ℝ) := mul_le_mul hpi hX'X (by linarith only [hX'100]) zero_le_one
          have hb : ((2 / Real.pi) * X') * L' ^ (U - V) ≤ (1 * (X : ℝ)) * ((2 : ℝ) ^ (V - U) * L ^ (U - V)) :=
            mul_le_mul ha hL'pow (by positivity) (by positivity)
          exact mul_le_mul hb h3L (by positivity) (by positivity)
      _ = (X : ℝ) * ((3 * (2 : ℝ) ^ (V - U)) * L ^ (U - V + 1)) := by
          rw [Real.rpow_add_one hLpos.ne']; ring
      _ ≤ (X : ℝ) * L ^ (-M1) := mul_le_mul_of_nonneg_left hL_pow hXpos.le
      _ = (X : ℝ) / L ^ M1 := by rw [Real.rpow_neg hLpos.le, div_eq_mul_inv]
  have hEc3 : X' * C_sing * Q ^ (-(1 / 2 : ℝ)) * lg ((N0 : ℝ) / y) * (5 : ℝ) ^ (N.primeFactors.card) ≤ (X : ℝ) / L ^ M1 := by
    have hQpow : Q ^ (-(1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (U / 2) * L ^ (-(U / 2)) := by
      dsimp only [Q]; rw [← Real.rpow_mul (by linarith only [hL'1] : 0 ≤ L')]
      have h1 : L' ^ (U * -(1 / 2 : ℝ)) ≤ (L / 2) ^ (U * -(1 / 2 : ℝ)) := by
        rw [Real.rpow_le_rpow_iff_of_neg (by linarith only [hL'1]) (by linarith only [hL100]) (by linarith only [hM1, hM2nn, hU])]; exact hL'
      refine h1.trans_eq ?_
      rw [Real.div_rpow hLpos.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
        show -(U * -(1 / 2 : ℝ)) = U / 2 by ring, show U * -(1 / 2 : ℝ) = -(U / 2) by ring]
    have hlgY : lg ((N0 : ℝ) / y) ≤ 2 * L :=
      (Real.log_le_log (by positivity) (div_le_self (by positivity) (by linarith only [hy10]))).trans hlgN0
    have hlgY0 : 0 ≤ lg ((N0 : ℝ) / y) := Real.log_nonneg (by linarith only [hY2'])
    have hL_pow : (2 * C_sing * (2 : ℝ) ^ (U / 2)) * L ^ (500 * M2 + 1 - U / 2) ≤ L ^ (-M1) := by
      have h1 : L ^ (500 * M2 + 1 - U / 2) ≤ L ^ (-M1 - 5) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hL100]) (by linarith only [hU])
      have h2 : L ^ (-M1) = L ^ (5 : ℝ) * L ^ (-M1 - 5) := by rw [← Real.rpow_add hLpos]; congr 1; ring
      rw [h2]; exact mul_le_mul hasymp4 h1 (by positivity) (by positivity)
    calc X' * C_sing * Q ^ (-(1 / 2 : ℝ)) * lg ((N0 : ℝ) / y) * (5 : ℝ) ^ (N.primeFactors.card)
        ≤ (X : ℝ) * C_sing * ((2 : ℝ) ^ (U / 2) * L ^ (-(U / 2))) * (2 * L) * L ^ (500 * M2) := by gcongr
      _ = (X : ℝ) * ((2 * C_sing * (2 : ℝ) ^ (U / 2)) * L ^ (500 * M2 + 1 - U / 2)) := by
          have hp : L ^ (500 * M2 + 1 - U / 2) = L ^ (-(U / 2)) * L * L ^ (500 * M2) := by
            rw [← Real.rpow_add_one hLpos.ne', ← Real.rpow_add hLpos]; congr 1; ring
          rw [hp]; ring
      _ ≤ (X : ℝ) * L ^ (-M1) := mul_le_mul_of_nonneg_left hL_pow hXpos.le
      _ = (X : ℝ) / L ^ M1 := by rw [Real.rpow_neg hLpos.le, div_eq_mul_inv]
  have hEd := single_block_d_bound C_ap hCap hUpos hVpos hX16 hXN0 hN02X hXN hN2X hX'100 hX'X hL100 hH03 hasymp2 hasymp5
  let A_sum : ℝ := ∑ p ∈ (Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊).filter (fun p => Nat.Prime p ∧ p + 2 ≤ N ∧ y < (maxPrimeFac (N - p) : ℝ)),
    evalStat w (N - p)
  let D_sum : ℝ := Sstar N * (∑ n ∈ (Icc 2 (N - 2)).filter (fun n => N - n ∈ Ioc ⌊X'⌋₊ ⌊2 * X'⌋₊ ∧ y < (maxPrimeFac n : ℝ)),
    rN N n * evalStat w n / lg ((N - n : ℕ) : ℝ))
  let M_sum : ℝ := ∑ e ∈ Icc 1 ⌊(N0 : ℝ) / y⌋₊, w.cstar e * Sstar N * rN N e *
    IeInt N0 e (max (qLoEff w e y N0 X') (((N : ℝ) - 2 * X') / (e : ℝ)))
      (min (qHiEff w e N0 X') (((N : ℝ) - X') / (e : ℝ)))
  let C_conv : ℂ := ∑' n : ℤ, fBlock X' n * gFun w X' y N0 ((N : ℤ) - n)
  let I_maj : ℂ := ∫ ϑ in Mset X' U V ∩ Set.Ico 0 1, expSum (fBlock X') ϑ * expSum (gFun w X' y N0) ϑ *
    cexp (-2 * (Real.pi : ℂ) * Complex.I * ((N : ℤ) : ℂ) * (ϑ : ℂ))
  have hAM : |A_sum - M_sum| ≤ 5 * (X : ℝ) / L ^ M1 := by
    have hnorm : |A_sum - M_sum| = ‖(A_sum : ℂ) - (M_sum : ℂ)‖ := by rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    have h1 : ‖(A_sum : ℂ) - C_conv‖ ≤ (X : ℝ) / L ^ M1 := by rw [norm_sub_rev]; exact hba.trans hEa
    have h2 : ‖C_conv - I_maj‖ ≤ (X : ℝ) / L ^ M1 := hminor
    have h3 : ‖I_maj - (M_sum : ℂ)‖ ≤ 3 * (X : ℝ) / L ^ M1 := by
      have hsum := hbc.trans (add_le_add (add_le_add hEc1 hEc2) hEc3)
      linarith only [hsum, show 3 * (X : ℝ) / L ^ M1 = 3 * ((X : ℝ) / L ^ M1) by ring]
    have htri := (norm_sub_le_norm_sub_add_norm_sub (A_sum : ℂ) C_conv (M_sum : ℂ)).trans
      (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub C_conv I_maj (M_sum : ℂ)))
    linarith only [h1, h2, h3, htri, show 3 * (X : ℝ) / L ^ M1 = 3 * ((X : ℝ) / L ^ M1) by ring,
      show 5 * (X : ℝ) / L ^ M1 = 5 * ((X : ℝ) / L ^ M1) by ring]
  have hDM : |D_sum - M_sum| ≤ (X : ℝ) / L ^ M1 := le_trans hbd hEd
  have htri : |A_sum - D_sum| ≤ |A_sum - M_sum| + |D_sum - M_sum| := by
    have h := abs_sub_le A_sum M_sum D_sum; rw [abs_sub_comm M_sum D_sum] at h; exact h
  linarith only [hAM, hDM, htri, show 5 * (X : ℝ) / L ^ M1 = 5 * ((X : ℝ) / L ^ M1) by ring,
    show 6 * (X : ℝ) / L ^ M1 = 6 * ((X : ℝ) / L ^ M1) by ring]


lemma prop12_1_eventually_bounds
    {A D ε0 K M1 M2 A' U V C_min X0_min C_ap C_sing : ℝ}
    (hA : 0 < A) (hD : 0 < D) (hε0 : 0 < ε0) (hK : K = A + 3)
    (hM2 : M2 = A + D + 2) (hU : 0 < U)
    (hCap : 0 < C_ap) :
    ∀ᶠ X : ℕ in atTop,
      16 ≤ X ∧
      (∀ a0 H0 : ℕ, X ≤ a0 → a0 + H0 ≤ 2 * X → (X : ℝ) ^ ((1 : ℝ) / 5) ≤ (H0 : ℝ) →
        (((Icc a0 (a0 + H0)).filter (fun N =>
          (lg (X : ℝ)) ^ (500 * M2) < (5 : ℝ) ^ (N.primeFactors.card))).card : ℝ) ≤
          2 * (H0 : ℝ) / (lg (X : ℝ)) ^ M2) ∧
      ((100 : ℝ) ≤ lg (X : ℝ) ∧
        3 * (2 : ℝ) ^ (V - U) ≤ (lg (X : ℝ)) ^ (3 : ℝ) ∧
        2 * C_sing * (2 : ℝ) ^ (U / 2) ≤ (lg (X : ℝ)) ^ (5 : ℝ) ∧
        (4 : ℝ) ≤ (lg (X : ℝ)) ^ (M2 - A) ∧
        8 * C_min * (2 : ℝ) ^ ((A' - 1) / 2) ≤ (lg (X : ℝ)) ^ ((5 : ℝ) / 2) ∧
        (K * lg (lg (X : ℝ)) / lg 2 + 2 ≤ lg (X : ℝ)) ∧
        (2 * (1 + (8 * lg (X : ℝ) + 2) ^ 2) ≤ (lg (X : ℝ)) ^ (3 : ℝ))) ∧
      (2 * (lg (X : ℝ)) ^ K ≤ (X : ℝ) ^ ((1 : ℝ) / 5) ∧
        2 * (lg (X : ℝ)) ^ (2 * U + V + K) < (X : ℝ) / 2 ∧
        (2000 * (C_ap * (U + 3) ^ 2 + 10)) * (lg (X : ℝ)) ^ (3 * U + 2 * V + 3 + M1) ≤ Real.sqrt (X : ℝ) ∧
        600 * (lg (X : ℝ)) ^ (M1 + 3) ≤ (X : ℝ) ^ ((2 : ℝ) / 3) ∧
        max X0_min 100 ≤ (X : ℝ) ^ ((1 : ℝ) / 2) ∧
        4 * (X : ℝ) ^ ((1 : ℝ) / 3) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) ∧
        (X : ℝ) ^ ((1 : ℝ) / 5) + 1 ≤ (X : ℝ) ^ ((8 : ℝ) / 33 + ε0)) ∧
      ((lg (X : ℝ)) ^ U < rexp (Real.sqrt (lg (X : ℝ))) ∧
        (20000 * (C_ap * (U + 3) ^ 2 + 20)) * (lg (X : ℝ)) ^ (3 * U + 2 * V + 4 + M1) ≤
          Real.sqrt (rexp (Real.sqrt (lg (X : ℝ)))) ∧
        2 * (X : ℝ) ^ (1 - 1 / Real.sqrt (lg (X : ℝ))) * rexp (12 * (2 * lg (lg (X : ℝ)) + 102)) ≤
          (X : ℝ) / (lg (X : ℝ)) ^ K ∧
        2 * rexp (Real.sqrt (lg (X : ℝ))) ≤ (X : ℝ)) := by
  have hev_L : ∀ᶠ X : ℕ in atTop,
      (100 : ℝ) ≤ lg (X : ℝ) ∧
      3 * (2 : ℝ) ^ (V - U) ≤ (lg (X : ℝ)) ^ (3 : ℝ) ∧
      2 * C_sing * (2 : ℝ) ^ (U / 2) ≤ (lg (X : ℝ)) ^ (5 : ℝ) ∧
      (4 : ℝ) ≤ (lg (X : ℝ)) ^ (M2 - A) ∧
      8 * C_min * (2 : ℝ) ^ ((A' - 1) / 2) ≤ (lg (X : ℝ)) ^ ((5 : ℝ) / 2) ∧
      (K * lg (lg (X : ℝ)) / lg 2 + 2 ≤ lg (X : ℝ)) ∧
      (2 * (1 + (8 * lg (X : ℝ) + 2) ^ 2) ≤ (lg (X : ℝ)) ^ (3 : ℝ)) := by
    have hLtop : Tendsto (fun X : ℕ => lg (X : ℝ)) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have h1 : ∀ᶠ X : ℕ in atTop, (100 : ℝ) ≤ lg (X : ℝ) := hLtop.eventually (eventually_ge_atTop 100)
    have h2 : ∀ᶠ X : ℕ in atTop, 3 * (2 : ℝ) ^ (V - U) ≤ (lg (X : ℝ)) ^ (3 : ℝ) :=
      hLtop.eventually ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3)).eventually (eventually_ge_atTop _))
    have h3 : ∀ᶠ X : ℕ in atTop, 2 * C_sing * (2 : ℝ) ^ (U / 2) ≤ (lg (X : ℝ)) ^ (5 : ℝ) :=
      hLtop.eventually ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5)).eventually (eventually_ge_atTop _))
    have h4 : ∀ᶠ X : ℕ in atTop, (4 : ℝ) ≤ (lg (X : ℝ)) ^ (M2 - A) :=
      hLtop.eventually ((tendsto_rpow_atTop (show 0 < M2 - A by linarith)).eventually (eventually_ge_atTop 4))
    have h5 : ∀ᶠ X : ℕ in atTop, 8 * C_min * (2 : ℝ) ^ ((A' - 1) / 2) ≤ (lg (X : ℝ)) ^ ((5 : ℝ) / 2) :=
      hLtop.eventually ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 2)).eventually (eventually_ge_atTop _))
    have h6 : ∀ᶠ X : ℕ in atTop, K * lg (lg (X : ℝ)) / lg 2 + 2 ≤ lg (X : ℝ) := by
      have hlg2 : 0 < lg 2 := Real.log_pos (by norm_num)
      have hc : 0 < lg 2 / (2 * K) := by rw [hK]; positivity
      filter_upwards [hLtop.eventually ((isLittleO_log_rpow_atTop zero_lt_one).bound hc), h1] with X hX hL100
      have hLL : 0 < lg (lg (X : ℝ)) := Real.log_pos (by linarith)
      simp only [Real.norm_eq_abs, abs_of_pos hLL, Real.rpow_one, abs_of_pos (show 0 < lg (X : ℝ) by linarith)] at hX
      have hmul : K * lg (lg (X : ℝ)) / lg 2 ≤ lg (X : ℝ) / 2 := by
        rw [div_le_iff₀ hlg2]
        have hK0 : 0 < K := by linarith
        have h1' : lg (lg (X : ℝ)) * (2 * K) ≤ lg 2 * lg (X : ℝ) := by
          have h := mul_le_mul_of_nonneg_right hX (show 0 ≤ 2 * K by linarith)
          rw [mul_right_comm, div_mul_cancel₀ _ (by linarith)] at h; exact h
        linarith
      linarith
    have h7 : ∀ᶠ X : ℕ in atTop, 2 * (1 + (8 * lg (X : ℝ) + 2) ^ 2) ≤ (lg (X : ℝ)) ^ (3 : ℝ) := by
      filter_upwards [hLtop.eventually (eventually_ge_atTop (200 : ℝ))] with X hL200
      have hL3 : (lg (X : ℝ)) ^ (3 : ℝ) = (lg (X : ℝ)) ^ 3 := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hL3]; nlinarith
    filter_upwards [h1, h2, h3, h4, h5, h6, h7] with X a1 a2 a3 a4 a5 a6 a7
    exact ⟨a1, a2, a3, a4, a5, a6, a7⟩
  have hev_pows : ∀ᶠ X : ℕ in atTop,
      2 * (lg (X : ℝ)) ^ K ≤ (X : ℝ) ^ ((1 : ℝ) / 5) ∧
      2 * (lg (X : ℝ)) ^ (2 * U + V + K) < (X : ℝ) / 2 ∧
      (2000 * (C_ap * (U + 3) ^ 2 + 10)) * (lg (X : ℝ)) ^ (3 * U + 2 * V + 3 + M1) ≤ Real.sqrt (X : ℝ) ∧
      600 * (lg (X : ℝ)) ^ (M1 + 3) ≤ (X : ℝ) ^ ((2 : ℝ) / 3) ∧
      max X0_min 100 ≤ (X : ℝ) ^ ((1 : ℝ) / 2) ∧
      4 * (X : ℝ) ^ ((1 : ℝ) / 3) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) ∧
      (X : ℝ) ^ ((1 : ℝ) / 5) + 1 ≤ (X : ℝ) ^ ((8 : ℝ) / 33 + ε0) := by
    have h1 := eventually_log_rpow_le_rpow K ((1 : ℝ) / 5) (by norm_num) (1 / 2) (by norm_num)
    have h2 := eventually_log_rpow_le_rpow (2 * U + V + K) 1 zero_lt_one (1 / 8) (by norm_num)
    have h3 := eventually_log_rpow_le_rpow (3 * U + 2 * V + 3 + M1) ((1 : ℝ) / 2) (by norm_num)
      (1 / (2000 * (C_ap * (U + 3) ^ 2 + 10))) (by positivity)
    have h4 := eventually_log_rpow_le_rpow (M1 + 3) ((2 : ℝ) / 3) (by norm_num) (1 / 600) (by norm_num)
    have h5 : ∀ᶠ X : ℕ in atTop, max X0_min 100 ≤ (X : ℝ) ^ ((1 : ℝ) / 2) :=
      tendsto_natCast_atTop_atTop.eventually ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually (eventually_ge_atTop _))
    have h6 : ∀ᶠ X : ℕ in atTop, (4 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 6) :=
      tendsto_natCast_atTop_atTop.eventually ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).eventually (eventually_ge_atTop 4))
    have h7 : ∀ᶠ X : ℕ in atTop, (2 : ℝ) ≤ (X : ℝ) ^ ((8 : ℝ) / 33 - (1 : ℝ) / 5) :=
      tendsto_natCast_atTop_atTop.eventually ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 8 / 33 - 1 / 5)).eventually (eventually_ge_atTop 2))
    filter_upwards [h1, h2, h3, h4, h5, h6, h7, eventually_ge_atTop (16 : ℕ)] with X a1 a2 a3 a4 a5 a6 a7 hX16
    have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
    refine ⟨by linarith, ?_, ?_, ?_, a5, ?_, ?_⟩
    · rw [Real.rpow_one] at a2; linarith
    · rw [Real.sqrt_eq_rpow]
      have hc : 0 < 2000 * (C_ap * (U + 3) ^ 2 + 10) := by positivity
      have := mul_le_mul_of_nonneg_left a3 hc.le
      rwa [← mul_assoc, mul_one_div_cancel hc.ne', one_mul] at this
    · linarith
    · have hmul : (X : ℝ) ^ ((1 : ℝ) / 6) * (X : ℝ) ^ ((1 : ℝ) / 3) = (X : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add hXpos]; norm_num
      nlinarith [mul_le_mul_of_nonneg_right a6 (Real.rpow_nonneg hXpos.le ((1 : ℝ) / 3))]
    · have hle : (X : ℝ) ^ ((8 : ℝ) / 33) ≤ (X : ℝ) ^ ((8 : ℝ) / 33 + ε0) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      have hmul : (X : ℝ) ^ ((8 : ℝ) / 33 - (1 : ℝ) / 5) * (X : ℝ) ^ ((1 : ℝ) / 5) = (X : ℝ) ^ ((8 : ℝ) / 33) := by
        rw [← Real.rpow_add hXpos]; norm_num
      have h15 : (1 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 5) := Real.one_le_rpow hX1 (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_right a7 (Real.rpow_nonneg hXpos.le ((1 : ℝ) / 5))]
  have hev_exp : ∀ᶠ X : ℕ in atTop,
      (lg (X : ℝ)) ^ U < rexp (Real.sqrt (lg (X : ℝ))) ∧
      (20000 * (C_ap * (U + 3) ^ 2 + 20)) * (lg (X : ℝ)) ^ (3 * U + 2 * V + 4 + M1) ≤
        Real.sqrt (rexp (Real.sqrt (lg (X : ℝ)))) ∧
      2 * (X : ℝ) ^ (1 - 1 / Real.sqrt (lg (X : ℝ))) * rexp (12 * (2 * lg (lg (X : ℝ)) + 102)) ≤
        (X : ℝ) / (lg (X : ℝ)) ^ K ∧
      2 * rexp (Real.sqrt (lg (X : ℝ))) ≤ (X : ℝ) := by
    have h1 := eventually_log_rpow_le_exp_log_rpow (U + 1) ((1 : ℝ) / 2) (by norm_num) 1 zero_lt_one
    have h2 := eventually_log_rpow_le_exp_log_rpow (3 * U + 2 * V + 4 + M1 + 1) ((1 : ℝ) / 2) (by norm_num) (1 / 2) (by norm_num)
    have h3 := eventually_log_rpow_le_exp_log_rpow (K + 25) ((1 : ℝ) / 2) (by norm_num) 1 zero_lt_one
    have hLtop : Tendsto (fun X : ℕ => lg (X : ℝ)) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [h1, h2, h3, hLtop.eventually (eventually_ge_atTop (max (20000 * (C_ap * (U + 3) ^ 2 + 20) + 1) (2 * rexp 1224 + 100))),
      eventually_ge_atTop (100 : ℕ)] with X a1 a2 a3 hLbig hX100
    have hL100 : (100 : ℝ) ≤ lg (X : ℝ) := le_trans (le_trans (by linarith [Real.exp_pos 1224]) (le_max_right _ _)) hLbig
    have hLpos : 0 < lg (X : ℝ) := by linarith
    have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
    have hsq_eq : (lg (X : ℝ)) ^ ((1 : ℝ) / 2) = Real.sqrt (lg (X : ℝ)) := (Real.sqrt_eq_rpow _).symm
    rw [hsq_eq, one_mul] at a1 a3
    rw [hsq_eq] at a2
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hlt : (lg (X : ℝ)) ^ U < (lg (X : ℝ)) ^ (U + 1) :=
        Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
      exact hlt.trans_le a1
    · have hsq_exp : Real.sqrt (rexp (Real.sqrt (lg (X : ℝ)))) = rexp ((1 / 2) * Real.sqrt (lg (X : ℝ))) := by
        rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
      rw [hsq_exp]
      have hc : 20000 * (C_ap * (U + 3) ^ 2 + 20) ≤ lg (X : ℝ) := le_trans (by linarith) (le_max_left _ _ |>.trans hLbig)
      have hpow : (lg (X : ℝ)) ^ (3 * U + 2 * V + 4 + M1 + 1) = (lg (X : ℝ)) ^ (3 * U + 2 * V + 4 + M1) * lg (X : ℝ) :=
        Real.rpow_add_one hLpos.ne' _
      exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans (by rw [mul_comm, ← hpow]; exact a2)
    · have hXpow : (X : ℝ) ^ (1 - 1 / Real.sqrt (lg (X : ℝ))) = (X : ℝ) * rexp (-Real.sqrt (lg (X : ℝ))) := by
        rw [Real.rpow_sub hXpos, Real.rpow_one, Real.rpow_def_of_pos hXpos, div_eq_mul_inv, ← Real.exp_neg]
        congr 2; have hsq0 : 0 < Real.sqrt (lg (X : ℝ)) := Real.sqrt_pos.mpr hLpos
        have hm : lg (X : ℝ) * (1 / Real.sqrt (lg (X : ℝ))) = Real.sqrt (lg (X : ℝ)) := by
          field_simp [hsq0.ne']; rw [Real.sq_sqrt hLpos.le]
        linarith
      have hLL : lg (lg (X : ℝ)) * 24 = lg ((lg (X : ℝ)) ^ (24 : ℝ)) := by dsimp only [lg]; rw [Real.log_rpow hLpos]; ring
      have hexp1 : rexp (12 * (2 * lg (lg (X : ℝ)) + 102)) = rexp 1224 * (lg (X : ℝ)) ^ (24 : ℝ) := by
        dsimp only [lg, rexp]
        rw [show 12 * (2 * Real.log (Real.log (X : ℝ)) + 102) = 1224 + Real.log (Real.log (X : ℝ)) * 24 by ring,
          Real.exp_add, show Real.log (Real.log (X : ℝ)) * 24 = Real.log ((Real.log (X : ℝ)) ^ (24 : ℝ)) from hLL,
          Real.exp_log (Real.rpow_pos_of_pos hLpos _)]
      rw [hXpow, hexp1, le_div_iff₀ (Real.rpow_pos_of_pos hLpos K)]
      have hc : 2 * rexp 1224 ≤ lg (X : ℝ) := le_trans (by linarith) (le_max_right _ _ |>.trans hLbig)
      have hpow : (lg (X : ℝ)) ^ (K + 25) = lg (X : ℝ) * (lg (X : ℝ)) ^ (24 : ℝ) * (lg (X : ℝ)) ^ K := by
        have h1' : (lg (X : ℝ)) ^ ((1 : ℝ) + (24 : ℝ)) = lg (X : ℝ) * (lg (X : ℝ)) ^ (24 : ℝ) :=
          Real.rpow_one_add' hLpos.le (by norm_num)
        rw [← h1', ← Real.rpow_add hLpos]; congr 1; ring
      have hprod : 2 * rexp 1224 * (lg (X : ℝ)) ^ (24 : ℝ) * (lg (X : ℝ)) ^ K ≤ rexp (Real.sqrt (lg (X : ℝ))) := by
        calc 2 * rexp 1224 * (lg (X : ℝ)) ^ (24 : ℝ) * (lg (X : ℝ)) ^ K
            ≤ lg (X : ℝ) * (lg (X : ℝ)) ^ (24 : ℝ) * (lg (X : ℝ)) ^ K :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)
          _ = (lg (X : ℝ)) ^ (K + 25) := hpow.symm
          _ ≤ rexp (Real.sqrt (lg (X : ℝ))) := a3
      have hmul : 2 * ((X : ℝ) * rexp (-Real.sqrt (lg (X : ℝ)))) * (rexp 1224 * (lg (X : ℝ)) ^ (24 : ℝ)) * (lg (X : ℝ)) ^ K =
          (X : ℝ) * (rexp (-Real.sqrt (lg (X : ℝ))) * (2 * rexp 1224 * (lg (X : ℝ)) ^ (24 : ℝ) * (lg (X : ℝ)) ^ K)) := by ring
      rw [hmul]
      have hle1 : rexp (-Real.sqrt (lg (X : ℝ))) * (2 * rexp 1224 * (lg (X : ℝ)) ^ (24 : ℝ) * (lg (X : ℝ)) ^ K) ≤ 1 := by
        calc _ ≤ rexp (-Real.sqrt (lg (X : ℝ))) * rexp (Real.sqrt (lg (X : ℝ))) :=
              mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      nlinarith
    · have h2le : lg 2 + Real.sqrt (lg (X : ℝ)) ≤ lg (X : ℝ) := by
        have hlg2 : lg 2 ≤ 1 := by dsimp only [lg]; rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
        have hsq : Real.sqrt (lg (X : ℝ)) ≤ lg (X : ℝ) / 2 := by
          rw [Real.sqrt_le_left (by linarith)]; nlinarith
        linarith
      calc 2 * rexp (Real.sqrt (lg (X : ℝ))) = rexp (lg 2 + Real.sqrt (lg (X : ℝ))) := by
            dsimp only [lg, rexp]; rw [Real.exp_add, Real.exp_log (by norm_num)]
        _ ≤ rexp (lg (X : ℝ)) := Real.exp_le_exp.mpr h2le
        _ = (X : ℝ) := Real.exp_log hXpos
  filter_upwards [eventually_ge_atTop (16 : ℕ), ordinary_targets_bound M2 (by linarith),
    hev_L, hev_pows, hev_exp] with X h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩


lemma prop12_1_minor_card_le
    {M1 M2 A' C_min X' H0_r : ℝ} (hA' : A' = 4 * M1 + 2 * M2 + 4) (hM1 : 1 ≤ M1) (hM2 : 1 ≤ M2)
    (hCmin : 0 < C_min)
    {X N0 H0 : ℕ} (hX16 : 16 ≤ X) (hL100 : 100 ≤ lg (X : ℝ))
    (hH0_r_le2 : H0_r ≤ 2 * (H0 : ℝ)) (hflZ : ⌊H0_r⌋ = (H0 : ℤ))
    (hX'half : (X : ℝ) ^ ((1 : ℝ) / 2) ≤ X') (hX'X : X' ≤ (X : ℝ))
    (err : ℤ → ℝ)
    (hL2 : ∑ z ∈ Icc ((N0 : ℤ) - ⌊H0_r⌋) ((N0 : ℤ) + ⌊H0_r⌋),
        (err z) ^ 2 ≤ C_min * H0_r * X' * (Real.log X') ^ ((1 - A') / 2) * (2 * (X : ℝ))) :
    let L := lg (X : ℝ)
    let Emin : Finset ℕ := (Icc N0 (min (N0 + H0) (2 * X))).filter (fun N : ℕ => (X : ℝ) / L ^ M1 < err (N : ℤ))
    (Emin.card : ℝ) ≤ 4 * C_min * (2 : ℝ) ^ ((A' - 1) / 2) * (H0 : ℝ) / L ^ (M2 + (3 : ℝ) / 2) := by
  intro L Emin
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hLpos : 0 < L := by linarith only [hL100]
  have hmark : (Emin.card : ℝ) * ((X : ℝ) / L ^ M1) ^ 2 ≤
      C_min * H0_r * X' * (lg X') ^ ((1 - A') / 2) * (2 * (X : ℝ)) := by
    have h1 : (Emin.card : ℝ) * ((X : ℝ) / L ^ M1) ^ 2 ≤ ∑ N ∈ Emin, (err (N : ℤ)) ^ 2 := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun N hN => pow_le_pow_left₀ (by positivity) (mem_filter.mp hN).2.le 2
    have hsub : Emin.image (fun N : ℕ => (N : ℤ)) ⊆ Icc ((N0 : ℤ) - ⌊H0_r⌋) ((N0 : ℤ) + ⌊H0_r⌋) := fun z hz => by
      rcases mem_image.mp hz with ⟨N, hN, rfl⟩
      have hNI := mem_Icc.mp (mem_filter.mp hN).1
      rw [mem_Icc, hflZ]; omega
    have h2 : (∑ N ∈ Emin, (err (N : ℤ)) ^ 2) ≤ ∑ z ∈ Icc ((N0 : ℤ) - ⌊H0_r⌋) ((N0 : ℤ) + ⌊H0_r⌋), (err z) ^ 2 := by
      rw [← sum_image (f := fun z : ℤ => (err z) ^ 2) (g := fun N : ℕ => (N : ℤ)) (fun _ _ _ _ h => Nat.cast_inj.mp h)]
      exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    exact h1.trans (h2.trans hL2)
  have hlgX' : L / 2 ≤ lg X' := by
    have h := Real.log_le_log (by positivity) hX'half
    rw [Real.log_rpow hXpos] at h; linarith only [h]
  have hpow_lg : (lg X') ^ ((1 - A') / 2) ≤ (2 : ℝ) ^ ((A' - 1) / 2) * L ^ ((1 - A') / 2) := by
    have hneg : (1 - A') / 2 < 0 := by linarith only [hA', hM1, hM2]
    have h1 : (lg X') ^ ((1 - A') / 2) ≤ (L / 2) ^ ((1 - A') / 2) := by
      rw [Real.rpow_le_rpow_iff_of_neg (by linarith only [hlgX', hL100]) (by linarith only [hL100]) hneg]; exact hlgX'
    refine h1.trans_eq ?_
    rw [Real.div_rpow hLpos.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
      show -((1 - A') / 2) = (A' - 1) / 2 by ring]
  have hrhs : C_min * H0_r * X' * (lg X') ^ ((1 - A') / 2) * (2 * (X : ℝ)) ≤
      (4 * C_min * (2 : ℝ) ^ ((A' - 1) / 2) * (H0 : ℝ) / L ^ (M2 + (3 : ℝ) / 2)) * ((X : ℝ) / L ^ M1) ^ 2 := by
    have hrp0 : 0 ≤ (lg X') ^ ((1 - A') / 2) := Real.rpow_nonneg (by linarith only [hlgX', hL100]) _
    have hX'0 : 0 ≤ X' := (Real.rpow_nonneg hXpos.le _).trans hX'half
    have h1 : C_min * H0_r ≤ C_min * (2 * (H0 : ℝ)) := mul_le_mul_of_nonneg_left hH0_r_le2 hCmin.le
    have h2 : C_min * H0_r * X' ≤ C_min * (2 * (H0 : ℝ)) * (X : ℝ) := mul_le_mul h1 hX'X hX'0 (by positivity)
    have h3 : C_min * H0_r * X' * (lg X') ^ ((1 - A') / 2) ≤
        C_min * (2 * (H0 : ℝ)) * (X : ℝ) * ((2 : ℝ) ^ ((A' - 1) / 2) * L ^ ((1 - A') / 2)) :=
      mul_le_mul h2 hpow_lg hrp0 (by positivity)
    have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ 2 * (X : ℝ) by positivity)
    refine h4.trans_eq ?_
    have hLsq : (L ^ M1) ^ 2 = L ^ (2 * M1) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le, Nat.cast_ofNat, mul_comm]
    have hLexp : L ^ ((1 - A') / 2) = (L ^ (M2 + (3 : ℝ) / 2) * L ^ (2 * M1))⁻¹ := by
      rw [← Real.rpow_add hLpos, ← Real.rpow_neg hLpos.le, show -(M2 + (3 : ℝ) / 2 + 2 * M1) = (1 - A') / 2 by linarith only [hA'] ]
    rw [div_pow, hLsq, hLexp, mul_inv]; ring
  exact le_of_mul_le_mul_right (hmark.trans hrhs) (by positivity)


lemma prop12_1_smooth_card_le {K : ℝ} {X : ℕ} (hX16 : 16 ≤ X) (hL100 : 100 ≤ lg (X : ℝ))
    (hsm_bd : 2 * (X : ℝ) ^ (1 - 1 / Real.sqrt (lg (X : ℝ))) * rexp (12 * (2 * lg (lg (X : ℝ)) + 102)) ≤ (X : ℝ) / (lg (X : ℝ)) ^ K) :
    ((((Icc 1 (2 * X)).filter (fun n => (maxPrimeFac n : ℝ) ≤ rexp (Real.sqrt (lg (X : ℝ))))).card) : ℝ) ≤ (X : ℝ) / (lg (X : ℝ)) ^ K := by
  set L := lg (X : ℝ); set y := rexp (Real.sqrt L)
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hLpos : 0 < L := by linarith only [hL100]
  have hsq10 : (10 : ℝ) ≤ Real.sqrt L := by rw [Real.le_sqrt (by norm_num) hLpos.le]; linarith only [hL100]
  have hy100 : 100 ≤ y := by
    have h10e : (2 : ℝ) ^ 10 ≤ y := by
      have : (2 : ℝ) ≤ rexp 1 := by linarith [Real.exp_one_gt_d9]
      calc (2 : ℝ) ^ 10 ≤ (rexp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) this 10
        _ = rexp 10 := by dsimp only [rexp]; rw [← Real.exp_nat_mul]; norm_num
        _ ≤ y := Real.exp_le_exp.mpr hsq10
    norm_num at h10e; linarith only [h10e]
  set α : ℝ := 1 - 1 / Real.sqrt L
  have hα0 : 1 / 2 ≤ α := by
    dsimp only [α]
    have : 1 / Real.sqrt L ≤ 1 / 2 := (div_le_div_iff₀ (by linarith only [hsq10]) (by norm_num)).mpr (by linarith only [hsq10])
    linarith only [this]
  have hα1 : α ≤ 1 := by dsimp only [α]; linarith only [show 0 ≤ 1 / Real.sqrt L by positivity]
  have hsm := smooth_count_bound (M := 2 * X) (by omega) hy100 hα0 hα1
  have h2Xα : ((2 * X : ℕ) : ℝ) ^ α ≤ 2 * (X : ℝ) ^ α := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) hXpos.le]
    exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1).trans_eq (Real.rpow_one 2)) (by positivity)
  have hy1α : y ^ (1 - α) = rexp 1 := by
    have hsq0 : Real.sqrt L ≠ 0 := by linarith only [hsq10]
    dsimp only [y, α, rexp]; rw [show 1 - (1 - 1 / Real.sqrt L) = 1 / Real.sqrt L by ring, ← Real.exp_mul]
    congr 1; field_simp [hsq0]
  have h4e : 4 * y ^ (1 - α) ≤ 12 := by rw [hy1α]; linarith [Real.exp_one_lt_d9]
  have hlgy : lg (lg y) ≤ lg L := by
    dsimp only [y, lg, rexp]; rw [Real.log_exp]
    exact Real.log_le_log (by linarith only [hsq10]) (by rw [Real.sqrt_le_left hLpos.le]; nlinarith only [hL100])
  have hexp_le : rexp (4 * y ^ (1 - α) * (2 * lg (lg y) + 102)) ≤ rexp (12 * (2 * lg L + 102)) := by
    have h0 : 0 ≤ 2 * lg (lg y) + 102 := by
      dsimp only [y, lg, rexp]; rw [Real.log_exp]; have := Real.log_nonneg (show (1 : ℝ) ≤ Real.sqrt L by linarith only [hsq10]); linarith only [this]
    exact Real.exp_le_exp.mpr (mul_le_mul h4e (by linarith only [hlgy]) h0 (by norm_num))
  exact hsm.trans ((mul_le_mul h2Xα hexp_le (Real.exp_pos _).le (by positivity)).trans hsm_bd)


lemma prop12_1_combine_blocks
    (w : Statistic) {A K M1 : ℝ} (hK : K = A + 3) (hM1 : M1 = A + 2)
    {X N i0 : ℕ} (hX16 : 16 ≤ X) (hXN : X ≤ N) (hN2X : N ≤ 2 * X)
    (hL100 : 100 ≤ lg (X : ℝ)) (hpolyL : 2 * (1 + (8 * lg (X : ℝ) + 2) ^ 2) ≤ (lg (X : ℝ)) ^ (3 : ℝ))
    (hi0_le : ((i0 + 1 : ℕ) : ℝ) ≤ lg (X : ℝ)) (h2i0_ge : (lg (X : ℝ)) ^ K ≤ (2 : ℝ) ^ i0)
    (hsm_le : ((((Icc 1 (2 * X)).filter (fun n => (maxPrimeFac n : ℝ) ≤ rexp (Real.sqrt (lg (X : ℝ))))).card) : ℝ) ≤ (X : ℝ) / (lg (X : ℝ)) ^ K)
    (hblock : ∀ j ∈ range (i0 + 1),
      |(∑ p ∈ (Ioc ⌊(X : ℝ) / (2 : ℝ) ^ j⌋₊ ⌊2 * ((X : ℝ) / (2 : ℝ) ^ j)⌋₊).filter
          (fun p => Nat.Prime p ∧ p + 2 ≤ N ∧ rexp (Real.sqrt (lg (X : ℝ))) < (maxPrimeFac (N - p) : ℝ)), evalStat w (N - p)) -
        Sstar N * (∑ n ∈ (Icc 2 (N - 2)).filter
          (fun n => N - n ∈ Ioc ⌊(X : ℝ) / (2 : ℝ) ^ j⌋₊ ⌊2 * ((X : ℝ) / (2 : ℝ) ^ j)⌋₊ ∧ rexp (Real.sqrt (lg (X : ℝ))) < (maxPrimeFac n : ℝ)),
          rN N n * evalStat w n / lg ((N - n : ℕ) : ℝ))| ≤ 6 * (X : ℝ) / (lg (X : ℝ)) ^ M1) :
    |(∑ p ∈ (range N).filter Nat.Prime, evalStat w (N - p)) -
      Sstar N * (∑ n ∈ Icc 2 (N - 2), rN N n * evalStat w n / lg ((N - n : ℕ) : ℝ))| ≤ 10 * (X : ℝ) / (lg (X : ℝ)) ^ A := by
  set L := lg (X : ℝ); set y := rexp (Real.sqrt L); let Xb : ℕ → ℝ := fun j => (X : ℝ) / (2 : ℝ) ^ j
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hLpos : 0 < L := by linarith only [hL100]
  obtain ⟨hd1, hd2⟩ := lhs_rhs_dyadic_decomp w (y := y) (m := i0) hX16 hXN hN2X
  have hsum_blocks : |(∑ j ∈ range (i0 + 1), ∑ p ∈ (Ioc ⌊Xb j⌋₊ ⌊2 * Xb j⌋₊).filter
        (fun p => Nat.Prime p ∧ p + 2 ≤ N ∧ y < (maxPrimeFac (N - p) : ℝ)), evalStat w (N - p)) -
      ∑ j ∈ range (i0 + 1), Sstar N * (∑ n ∈ (Icc 2 (N - 2)).filter
        (fun n => N - n ∈ Ioc ⌊Xb j⌋₊ ⌊2 * Xb j⌋₊ ∧ y < (maxPrimeFac n : ℝ)),
        rN N n * evalStat w n / lg ((N - n : ℕ) : ℝ))| ≤ 6 * (X : ℝ) / L ^ A := by
    rw [← sum_sub_distrib]
    calc |∑ j ∈ range (i0 + 1), _| ≤ ∑ _j ∈ range (i0 + 1), (6 * (X : ℝ) / L ^ M1) :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum hblock)
      _ = ((i0 + 1 : ℕ) : ℝ) * (6 * (X : ℝ) / L ^ M1) := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ L * (6 * (X : ℝ) / L ^ M1) := mul_le_mul_of_nonneg_right hi0_le (by positivity)
      _ ≤ 6 * (X : ℝ) / L ^ A := by
          have h1 : L ^ (A + 1) ≤ L ^ M1 := Real.rpow_le_rpow_of_exponent_le (by linarith only [hL100]) (by linarith only [hM1])
          rw [Real.rpow_add_one hLpos.ne'] at h1
          have h2 : L / L ^ M1 ≤ 1 / L ^ A := by rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hLpos M1) (Real.rpow_pos_of_pos hLpos A)]; linarith only [h1]
          calc L * (6 * (X : ℝ) / L ^ M1) = 6 * (X : ℝ) * (L / L ^ M1) := by ring
            _ ≤ 6 * (X : ℝ) * (1 / L ^ A) := mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = 6 * (X : ℝ) / L ^ A := by ring
  have hXb_le : Xb i0 ≤ (X : ℝ) / L ^ K := div_le_div_of_nonneg_left hXpos.le (Real.rpow_pos_of_pos hLpos K) h2i0_ge
  have hrem : (Xb i0 + ((((Icc 1 (2 * X)).filter (fun n => (maxPrimeFac n : ℝ) ≤ y)).card) : ℝ)) +
      (4 * lg (2 * (X : ℝ)) + 2) ^ 2 * (Xb i0 + ((((Icc 1 (2 * X)).filter (fun n => (maxPrimeFac n : ℝ) ≤ y)).card) : ℝ)) ≤
      (X : ℝ) / L ^ A := by
    have hlg2X : lg (2 * (X : ℝ)) ≤ 2 * L := by
      dsimp only [L, lg]; rw [Real.log_mul (by norm_num) hXpos.ne']
      have h2 : Real.log 2 ≤ 1 := by rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
      linarith only [h2, hL100]
    have hsq : (4 * lg (2 * (X : ℝ)) + 2) ^ 2 ≤ (8 * L + 2) ^ 2 := by
      have hlg0 : 0 ≤ lg (2 * (X : ℝ)) := Real.log_nonneg (by linarith only [hX1])
      exact pow_le_pow_left₀ (by linarith only [hlg0]) (by linarith only [hlg2X]) 2
    have hsum_rem : Xb i0 + ((((Icc 1 (2 * X)).filter (fun n => (maxPrimeFac n : ℝ) ≤ y)).card) : ℝ) ≤ 2 * ((X : ℝ) / L ^ K) := by
      linarith only [hXb_le, hsm_le]
    have hfac : (1 + (4 * lg (2 * (X : ℝ)) + 2) ^ 2) * (Xb i0 + ((((Icc 1 (2 * X)).filter (fun n => (maxPrimeFac n : ℝ) ≤ y)).card) : ℝ)) ≤
        (1 + (8 * L + 2) ^ 2) * (2 * ((X : ℝ) / L ^ K)) :=
      mul_le_mul (by linarith only [hsq]) hsum_rem (by positivity) (by positivity)
    have hK_eq : L ^ K = L ^ A * L ^ (3 : ℝ) := by rw [← Real.rpow_add hLpos, hK]
    have hdiv : (1 + (8 * L + 2) ^ 2) * (2 * ((X : ℝ) / L ^ K)) ≤ (X : ℝ) / L ^ A := by
      rw [hK_eq, show (1 + (8 * L + 2) ^ 2) * (2 * ((X : ℝ) / (L ^ A * L ^ (3 : ℝ)))) =
        ((X : ℝ) / L ^ A) * (2 * (1 + (8 * L + 2) ^ 2) / L ^ (3 : ℝ)) by ring]
      have hle1 : 2 * (1 + (8 * L + 2) ^ 2) / L ^ (3 : ℝ) ≤ 1 := (div_le_one (Real.rpow_pos_of_pos hLpos _)).mpr hpolyL
      exact (mul_le_mul_of_nonneg_left hle1 (by positivity)).trans_eq (mul_one _)
    linarith only [hfac, hdiv]
  let P_tot := ∑ p ∈ (range N).filter Nat.Prime, evalStat w (N - p)
  let P_blk := ∑ j ∈ range (i0 + 1), ∑ p ∈ (Ioc ⌊Xb j⌋₊ ⌊2 * Xb j⌋₊).filter
      (fun p => Nat.Prime p ∧ p + 2 ≤ N ∧ y < (maxPrimeFac (N - p) : ℝ)), evalStat w (N - p)
  let Q_blk := ∑ j ∈ range (i0 + 1), Sstar N * (∑ n ∈ (Icc 2 (N - 2)).filter
      (fun n => N - n ∈ Ioc ⌊Xb j⌋₊ ⌊2 * Xb j⌋₊ ∧ y < (maxPrimeFac n : ℝ)),
      rN N n * evalStat w n / lg ((N - n : ℕ) : ℝ))
  let Q_tot := Sstar N * (∑ n ∈ Icc 2 (N - 2), rN N n * evalStat w n / lg ((N - n : ℕ) : ℝ))
  have htri : |P_tot - Q_tot| ≤ |P_tot - P_blk| + (|P_blk - Q_blk| + |Q_tot - Q_blk|) := by
    have h1 := (abs_sub_le P_tot P_blk Q_tot).trans (add_le_add le_rfl (abs_sub_le P_blk Q_blk Q_tot))
    rwa [abs_sub_comm Q_blk Q_tot] at h1
  have hXLA : 0 ≤ (X : ℝ) / L ^ A := by positivity
  linarith only [htri, hd1, hd2, hsum_blocks, hrem, hXLA,
    show 10 * (X : ℝ) / L ^ A = 10 * ((X : ℝ) / L ^ A) by ring,
    show 6 * (X : ℝ) / L ^ A = 6 * ((X : ℝ) / L ^ A) by ring]

end
end MAM

noncomputable section

open Finset Filter MeasureTheory
open scoped BigOperators Interval Classical
open MAM


theorem prop12_1_model_comparison
    (A D ε : ℝ) (hA : 0 < A) (hD : 0 < D) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℕ, 16 ≤ X0 ∧ ∀ X : ℕ, X0 ≤ X →
      ∀ W : List Statistic, (W.length : ℝ) ≤ (Real.log (X : ℝ)) ^ D →
        ∀ a len : ℕ, X ≤ a → a + len ≤ 2 * X → (X : ℝ) ^ ((8 : ℝ) / 33 + ε) ≤ (len : ℝ) →
          ∃ E : Finset ℕ, E ⊆ Finset.Icc a (a + len) ∧
            (E.card : ℝ) ≤ C * (len : ℝ) / (Real.log (X : ℝ)) ^ A ∧
            ∀ N ∈ Finset.Icc a (a + len), N ∉ E →
              ∀ w ∈ W,
                |(∑ p ∈ (Finset.range N).filter Nat.Prime, evalStat w (N - p)) -
                  Sstar N * (∑ n ∈ Finset.Icc 2 (N - 2),
                    rN N n * evalStat w n / Real.log ((N - n : ℕ) : ℝ))| ≤
                  C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  let ε0 : ℝ := min (ε / 2) (1 / 100)
  have hε0 : 0 < ε0 := lt_min (by linarith) (by norm_num)
  have hε0_half : ε0 ≤ ε / 2 := min_le_left _ _
  have hε0_small : ε0 ≤ 1 / 100 := min_le_right _ _
  let K : ℝ := A + 3; let M1 : ℝ := A + 2; let M2 : ℝ := A + D + 2
  let A' : ℝ := 4 * M1 + 2 * M2 + 4
  rcases short_minor_arcs_L2_sum A' ε0 (by dsimp only [A', M1, M2]; linarith) hε0 with ⟨Ustar, _, hUall⟩
  let U : ℝ := max Ustar (2 * M1 + 1000 * M2 + 12)
  rcases hUall U (le_max_left _ _) with ⟨Vstar, _, hVall⟩
  let V : ℝ := max Vstar (U + M1 + 4)
  rcases hVall V (le_max_left _ _) with ⟨C_min, hCmin, X0_min, hX0min, hmin_bound⟩
  rcases grh_ap_error with ⟨C_ap, hCap, hgrh⟩
  rcases sing_series_bridge with ⟨C_sing, hCsing, hsing⟩
  have hU_ge : 2 * M1 + 1000 * M2 + 12 ≤ U := le_max_right _ _
  have hV_ge : U + M1 + 4 ≤ V := le_max_right _ _
  have hUpos : 0 < U := by dsimp only [M1, M2] at hU_ge; linarith
  have hVpos : 0 < V := by dsimp only [M1] at hV_ge; linarith
  have hev_all := prop12_1_eventually_bounds (A := A) (D := D) (ε0 := ε0) (K := K) (M1 := M1) (M2 := M2)
    (A' := A') (U := U) (V := V) (C_min := C_min) (X0_min := X0_min) (C_ap := C_ap) (C_sing := C_sing)
    hA hD hε0 rfl rfl hUpos hCap
  rcases Filter.eventually_atTop.mp hev_all with ⟨X0_raw, hX0_all⟩
  refine ⟨10, by norm_num, max X0_raw 16, le_max_right _ _, fun X hX W hWlen a len ha htop hlen => ?_⟩
  rcases hX0_all X (le_trans (le_max_left _ _) hX) with
    ⟨hX16, hord_bd, ⟨hL100, has3, has4, hM2A, hCminL, hi0L, hpolyL⟩,
      ⟨hLK, hdisjX, has1, has5, hX0half, h4X3, hH05⟩, ⟨hQy, has2, hsm_bd, h2yX⟩⟩
  set L : ℝ := lg (X : ℝ)
  set y : ℝ := rexp (Real.sqrt L)
  set i0 : ℕ := Nat.ceil (K * lg L / lg 2)
  let Xb : ℕ → ℝ := fun j => (X : ℝ) / (2 : ℝ) ^ j
  set H0_r : ℝ := (X : ℝ) ^ ((8 : ℝ) / 33 + ε0)
  set H0 : ℕ := ⌊H0_r⌋₊
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hLpos : 0 < L := by linarith
  have hlg2_pos : 0 < lg 2 := Real.log_pos (by norm_num)
  have hi0_le : ((i0 + 1 : ℕ) : ℝ) ≤ L := by
    have hK0 : 0 ≤ K * lg L / lg 2 := by dsimp only [K]; have := Real.log_nonneg (show (1 : ℝ) ≤ L by linarith); positivity
    have h1 := Nat.ceil_lt_add_one hK0
    push_cast; linarith
  have h2i0_ge : L ^ K ≤ (2 : ℝ) ^ i0 := by
    have h1 : K * lg L ≤ (i0 : ℝ) * lg 2 := (div_le_iff₀ hlg2_pos).mp (Nat.le_ceil _)
    rw [Real.rpow_def_of_pos hLpos, ← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ i0), Real.log_pow]
    exact Real.exp_le_exp.mpr (by linarith)
  have h2i0_le : (2 : ℝ) ^ i0 ≤ 2 * L ^ K := by
    have hK0 : 0 ≤ K * lg L / lg 2 := by dsimp only [K]; have := Real.log_nonneg (show (1 : ℝ) ≤ L by linarith); positivity
    have h1 : (i0 : ℝ) * lg 2 ≤ K * lg L + lg 2 := by
      have := Nat.ceil_lt_add_one hK0
      have := (lt_div_iff₀ hlg2_pos).mp (show (i0 : ℝ) - 1 < K * lg L / lg 2 by linarith)
      linarith
    have h2LK : 2 * L ^ K = rexp (lg 2 + K * lg L) := by
      dsimp only [lg, rexp]; rw [Real.exp_add, Real.exp_log (by norm_num), Real.rpow_def_of_pos hLpos, mul_comm (Real.log L) K]
    rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ i0), Real.log_pow, h2LK]
    exact Real.exp_le_exp.mpr (by linarith)
  have hXb_lo : ∀ j ∈ range (i0 + 1), (X : ℝ) ^ ((4 : ℝ) / 5) ≤ Xb j ∧ (X : ℝ) / (2 * L ^ K) ≤ Xb j ∧ Xb j ≤ (X : ℝ) := fun j hj => by
    have hji0 : j ≤ i0 := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have h2j : (2 : ℝ) ^ j ≤ 2 * L ^ K := (pow_le_pow_right₀ (by norm_num) hji0).trans h2i0_le
    have hlo1 : (X : ℝ) / (2 * L ^ K) ≤ Xb j := div_le_div_of_nonneg_left hXpos.le (by positivity) h2j
    have hlo2 : (X : ℝ) ^ ((4 : ℝ) / 5) ≤ (X : ℝ) / (2 * L ^ K) := by
      rw [le_div_iff₀ (by positivity)]
      have hm : (X : ℝ) ^ ((4 : ℝ) / 5) * (X : ℝ) ^ ((1 : ℝ) / 5) = (X : ℝ) := by rw [← Real.rpow_add hXpos]; norm_num
      exact (mul_le_mul_of_nonneg_left hLK (Real.rpow_nonneg hXpos.le ((4 : ℝ) / 5))).trans_eq hm
    have hhi : Xb j ≤ (X : ℝ) := div_le_self hXpos.le (one_le_pow₀ (by norm_num))
    exact ⟨hlo2.trans hlo1, hlo1, hhi⟩
  have hH0_ge5 : (X : ℝ) ^ ((1 : ℝ) / 5) ≤ (H0 : ℝ) := by linarith [Nat.lt_floor_add_one H0_r]
  have hH0_pos : 1 ≤ H0 := by
    have h1 : (1 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 5) := Real.one_le_rpow hX1 (by norm_num)
    exact_mod_cast (h1.trans hH0_ge5)
  have hH0_le_r : (H0 : ℝ) ≤ H0_r := Nat.floor_le (by positivity)
  have hH0_r_le2 : H0_r ≤ 2 * (H0 : ℝ) := by
    have h1 : (1 : ℝ) ≤ (H0 : ℝ) := by exact_mod_cast hH0_pos
    linarith [Nat.lt_floor_add_one H0_r]
  have hH0_le_len : (H0 : ℝ) ≤ (len : ℝ) :=
    hH0_le_r.trans ((Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)).trans hlen)
  have hH0_le_3 : (H0 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 3) :=
    hH0_le_r.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))
  have hH0_le_X : H0 ≤ X := by
    have h1 : (H0 : ℝ) ≤ (X : ℝ) := hH0_le_3.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (1 : ℝ) / 3 ≤ 1))
    exact_mod_cast h1
  let Wfin : Finset Statistic := W.toFinset
  let Eord : ℕ → Finset ℕ := fun N0 =>
    (Icc (min N0 (2 * X - H0)) (min N0 (2 * X - H0) + H0)).filter (fun N => L ^ (500 * M2) < (5 : ℝ) ^ (N.primeFactors.card))
  let Emin : ℕ → Statistic → ℕ → Finset ℕ := fun N0 w j =>
    (Icc N0 (min (N0 + H0) (2 * X))).filter fun N =>
      (X : ℝ) / L ^ M1 <
        ‖(∑' n : ℤ, fBlock (Xb j) n * gFun w (Xb j) y N0 ((N : ℤ) - n)) -
          (∫ ϑ in Mset (Xb j) U V ∩ Set.Ico 0 1, expSum (fBlock (Xb j)) ϑ * expSum (gFun w (Xb j) y N0) ϑ *
            cexp (-2 * (Real.pi : ℂ) * Complex.I * ((N : ℤ) : ℂ) * (ϑ : ℂ)))‖
  let Ewin : ℕ → Finset ℕ := fun N0 =>
    (Eord N0 ∩ Icc N0 (min (N0 + H0) (2 * X))) ∪ (Wfin.biUnion fun w => (range (i0 + 1)).biUnion fun j => Emin N0 w j)
  let E : Finset ℕ := ((range (len / H0 + 1)).biUnion fun k => Ewin (a + min (k * H0) len)) ∩ Icc a (a + len)
  have hEwin_card : ∀ N0 : ℕ, X ≤ N0 → N0 ≤ 2 * X → ((Ewin N0).card : ℝ) ≤ (H0 : ℝ) / L ^ A := fun N0 hXN0 hN02X => by
    have hord_c : ((Eord N0 ∩ Icc N0 (min (N0 + H0) (2 * X))).card : ℝ) ≤ (H0 : ℝ) / (2 * L ^ A) := by
      have h1 : ((Eord N0 ∩ Icc N0 (min (N0 + H0) (2 * X))).card : ℝ) ≤ ((Eord N0).card : ℝ) := by
        exact_mod_cast card_le_card inter_subset_left
      have h2 := hord_bd (min N0 (2 * X - H0)) H0 (le_min hXN0 (by omega)) (by omega) hH0_ge5
      have h3 : 2 * (H0 : ℝ) / L ^ M2 ≤ (H0 : ℝ) / (2 * L ^ A) := by
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hLpos M2) (by positivity)]
        have hp : L ^ M2 = L ^ A * L ^ (M2 - A) := by rw [← Real.rpow_add hLpos]; congr 1; ring
        rw [hp]
        have h4 := mul_le_mul_of_nonneg_left hM2A (show 0 ≤ (H0 : ℝ) * L ^ A by positivity)
        linarith only [h4]
      exact h1.trans (h2.trans h3)
    have hmin_c : ∀ w ∈ Wfin, ∀ j ∈ range (i0 + 1),
        ((Emin N0 w j).card : ℝ) ≤ 4 * C_min * (2 : ℝ) ^ ((A' - 1) / 2) * (H0 : ℝ) / L ^ (M2 + (3 : ℝ) / 2) := fun w _ j hj => by
      obtain ⟨hXb45, _, hXbX⟩ := hXb_lo j hj
      have hXb_half : (X : ℝ) ^ ((1 : ℝ) / 2) ≤ Xb j :=
        (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (1 : ℝ) / 2 ≤ 4 / 5)).trans hXb45
      have hXb_min : X0_min ≤ Xb j := (le_max_left X0_min 100).trans (hX0half.trans hXb_half)
      have hXb_100 : 100 ≤ Xb j := (le_max_right X0_min 100).trans (hX0half.trans hXb_half)
      have hH_lo : (Xb j) ^ ((8 : ℝ) / 33 + ε0) ≤ H0_r :=
        Real.rpow_le_rpow (by linarith only [hXb_100]) hXbX (by linarith only [hε0])
      have hH_hi : H0_r ≤ (Xb j) ^ ((1 : ℝ) / 3) := by
        have h1 : (X : ℝ) ^ (3 * ((8 : ℝ) / 33 + ε0)) ≤ (X : ℝ) ^ ((4 : ℝ) / 5) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε0_small])
        have h2 := Real.rpow_le_rpow (by positivity) (h1.trans hXb45) (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rwa [← Real.rpow_mul hXpos.le, show 3 * ((8 : ℝ) / 33 + ε0) * (1 / 3) = (8 : ℝ) / 33 + ε0 by ring] at h2
      have hsupp : (Function.support (gFun w (Xb j) y N0)).Finite :=
        (Icc (2 : ℤ) (N0 : ℤ)).finite_toSet.subset fun n hn => by
          by_contra hnot; exact hn (gFun_support w (Xb j) y N0 n hnot)
      have hL2 := (hmin_bound (Xb j) hXb_min H0_r hH_lo hH_hi (gFun w (Xb j) y N0) hsupp (N0 : ℤ)).trans
        (mul_le_mul_of_nonneg_left ((tsum_norm_sq_gFun_le (by linarith [Real.exp_one_lt_d9]) w y N0).trans (by exact_mod_cast hN02X : (N0 : ℝ) ≤ 2 * (X : ℝ)))
          (by
            have h1 : 0 ≤ Real.log (Xb j) := Real.log_nonneg (by linarith only [hXb_100])
            have h2 : 0 ≤ Xb j := by linarith only [hXb_100]
            positivity))
      have hflZ : ⌊H0_r⌋ = (H0 : ℤ) := by
        dsimp only [H0]; rw [Int.floor_eq_iff]; constructor
        · exact_mod_cast Nat.floor_le (by positivity : 0 ≤ H0_r)
        · exact_mod_cast Nat.lt_floor_add_one H0_r
      exact prop12_1_minor_card_le (M1 := M1) (M2 := M2) (A' := A') (C_min := C_min) (X' := Xb j) (H0_r := H0_r)
        rfl (by dsimp only [M1]; linarith only [hA]) (by dsimp only [M2]; linarith only [hA, hD])
        hCmin hX16 hL100 hH0_r_le2 hflZ hXb_half hXbX
        (fun z : ℤ => ‖(∑' n : ℤ, fBlock (Xb j) n * gFun w (Xb j) y N0 (z - n)) -
          (∫ ϑ in Mset (Xb j) U V ∩ Set.Ico 0 1, expSum (fBlock (Xb j)) ϑ * expSum (gFun w (Xb j) y N0) ϑ *
            cexp (-2 * (Real.pi : ℂ) * Complex.I * (z : ℂ) * (ϑ : ℂ)))‖) hL2
    have hmin_tot : (((Wfin.biUnion fun w => (range (i0 + 1)).biUnion fun j => Emin N0 w j).card) : ℝ) ≤ (H0 : ℝ) / (2 * L ^ A) := by
      have hc1 : (Wfin.biUnion fun w => (range (i0 + 1)).biUnion fun j => Emin N0 w j).card ≤
          ∑ w ∈ Wfin, ∑ j ∈ range (i0 + 1), (Emin N0 w j).card :=
        card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le)
      have hWc : (Wfin.card : ℝ) ≤ L ^ D := (by exact_mod_cast List.toFinset_card_le W : (Wfin.card : ℝ) ≤ (W.length : ℝ)).trans hWlen
      calc (((Wfin.biUnion fun w => (range (i0 + 1)).biUnion fun j => Emin N0 w j).card) : ℝ)
          ≤ ∑ w ∈ Wfin, ∑ j ∈ range (i0 + 1), ((Emin N0 w j).card : ℝ) := by exact_mod_cast hc1
        _ ≤ ∑ _w ∈ Wfin, ∑ _j ∈ range (i0 + 1), (4 * C_min * (2 : ℝ) ^ ((A' - 1) / 2) * (H0 : ℝ) / L ^ (M2 + (3 : ℝ) / 2)) :=
            sum_le_sum fun w hw => sum_le_sum fun j hj => hmin_c w hw j hj
        _ = (Wfin.card : ℝ) * ((i0 + 1 : ℕ) : ℝ) * (4 * C_min * (2 : ℝ) ^ ((A' - 1) / 2) * (H0 : ℝ) / L ^ (M2 + (3 : ℝ) / 2)) := by
            simp only [sum_const, card_range, nsmul_eq_mul]; ring
        _ ≤ (L ^ D) * L * (4 * C_min * (2 : ℝ) ^ ((A' - 1) / 2) * (H0 : ℝ) / L ^ (M2 + (3 : ℝ) / 2)) := by gcongr
        _ ≤ (H0 : ℝ) / (2 * L ^ A) := by
            rw [le_div_iff₀ (by positivity)]
            have hpow : L ^ (M2 + (3 : ℝ) / 2) = L ^ D * L * L ^ A * L ^ ((5 : ℝ) / 2) := by
              rw [← Real.rpow_add_one hLpos.ne', ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; dsimp only [M2]; ring
            have hmul : L ^ D * L * (4 * C_min * (2 : ℝ) ^ ((A' - 1) / 2) * (H0 : ℝ) / L ^ (M2 + (3 : ℝ) / 2)) * (2 * L ^ A) =
                (H0 : ℝ) * (8 * C_min * (2 : ℝ) ^ ((A' - 1) / 2) / L ^ ((5 : ℝ) / 2)) := by
              rw [hpow]; field_simp [(Real.rpow_pos_of_pos hLpos D).ne', hLpos.ne',
                (Real.rpow_pos_of_pos hLpos A).ne', (Real.rpow_pos_of_pos hLpos ((5 : ℝ) / 2)).ne']; ring
            rw [hmul]
            have hle1 : 8 * C_min * (2 : ℝ) ^ ((A' - 1) / 2) / L ^ ((5 : ℝ) / 2) ≤ 1 :=
              (div_le_one (Real.rpow_pos_of_pos hLpos _)).mpr hCminL
            exact (mul_le_mul_of_nonneg_left hle1 (Nat.cast_nonneg H0)).trans_eq (mul_one _)
    have hu : ((Ewin N0).card : ℝ) ≤
        ((Eord N0 ∩ Icc N0 (min (N0 + H0) (2 * X))).card : ℝ) +
        (((Wfin.biUnion fun w => (range (i0 + 1)).biUnion fun j => Emin N0 w j).card) : ℝ) := by
      exact_mod_cast card_union_le _ _
    have hhalf : (H0 : ℝ) / (2 * L ^ A) + (H0 : ℝ) / (2 * L ^ A) = (H0 : ℝ) / L ^ A := by ring
    linarith
  refine ⟨E, inter_subset_right, ?_, ?_⟩
  · have hEcard : (E.card : ℝ) ≤ ∑ k ∈ range (len / H0 + 1), ((Ewin (a + min (k * H0) len)).card : ℝ) := by
      have h1 : E.card ≤ ∑ k ∈ range (len / H0 + 1), (Ewin (a + min (k * H0) len)).card :=
        (card_le_card inter_subset_left).trans card_biUnion_le
      exact_mod_cast h1
    have hwin_sum : (∑ k ∈ range (len / H0 + 1), ((Ewin (a + min (k * H0) len)).card : ℝ)) ≤
        ((len / H0 + 1 : ℕ) : ℝ) * ((H0 : ℝ) / L ^ A) := by
      calc _ ≤ ∑ _k ∈ range (len / H0 + 1), ((H0 : ℝ) / L ^ A) :=
            sum_le_sum fun k _ => hEwin_card (a + min (k * H0) len) (by omega) (by have := min_le_right (k * H0) len; omega)
        _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
    have hdiv_le : ((len / H0 + 1 : ℕ) : ℝ) ≤ 2 * (len : ℝ) / (H0 : ℝ) := by
      have h1 : ((len / H0 : ℕ) : ℝ) ≤ (len : ℝ) / (H0 : ℝ) := by
        rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self len H0
      have h2 : (1 : ℝ) ≤ (len : ℝ) / (H0 : ℝ) := (one_le_div (by positivity)).mpr hH0_le_len
      push_cast; linarith only [h1, h2, show 2 * (len : ℝ) / (H0 : ℝ) = 2 * ((len : ℝ) / (H0 : ℝ)) by ring]
    calc (E.card : ℝ) ≤ ((len / H0 + 1 : ℕ) : ℝ) * ((H0 : ℝ) / L ^ A) := hEcard.trans hwin_sum
      _ ≤ (2 * (len : ℝ) / (H0 : ℝ)) * ((H0 : ℝ) / L ^ A) := mul_le_mul_of_nonneg_right hdiv_le (by positivity)
      _ = 2 * (len : ℝ) / L ^ A := by field_simp [show (H0 : ℝ) ≠ 0 by positivity]
      _ ≤ 10 * (len : ℝ) / L ^ A := by
          have : 0 ≤ (len : ℝ) / L ^ A := by positivity
          linarith [show 2 * (len : ℝ) / L ^ A = 2 * ((len : ℝ) / L ^ A) by ring,
            show 10 * (len : ℝ) / L ^ A = 10 * ((len : ℝ) / L ^ A) by ring]
  · intro N hN hNnotE w hw
    have hNI := mem_Icc.mp hN
    let k : ℕ := (N - a) / H0
    let N0 : ℕ := a + min (k * H0) len
    have hk_mem : k ∈ range (len / H0 + 1) := mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
    have hkh : k * H0 ≤ N - a := Nat.div_mul_le_self (N - a) H0
    have hN0_eq : N0 = a + k * H0 := by dsimp only [N0]; rw [min_eq_left (by omega)]
    have hN_in_win : N ∈ Icc N0 (min (N0 + H0) (2 * X)) := by
      have hlt : N - a < k * H0 + H0 := by
        have hdm := Nat.div_add_mod (N - a) H0
        have hml := Nat.mod_lt (N - a) (by omega : 0 < H0)
        dsimp only [k]; rw [mul_comm]; omega
      rw [mem_Icc, hN0_eq]; exact ⟨by omega, le_min (by omega) (by omega)⟩
    have hNnotWin : N ∉ Ewin N0 := fun h => hNnotE (mem_inter.mpr ⟨mem_biUnion.mpr ⟨k, hk_mem, h⟩, hN⟩)
    have hN_ord : (5 : ℝ) ^ (N.primeFactors.card) ≤ L ^ (500 * M2) := by
      by_contra hgt; push Not at hgt
      have hN_in_a0 : N ∈ Icc (min N0 (2 * X - H0)) (min N0 (2 * X - H0) + H0) := by
        have h1 := mem_Icc.mp hN_in_win; rw [mem_Icc]; constructor
        · exact le_trans (min_le_left _ _) h1.1
        · by_cases hle : N0 ≤ 2 * X - H0
          · rw [min_eq_left hle]; exact le_trans h1.2 (min_le_left _ _)
          · rw [min_eq_right (by omega)]; have : 2 * X - H0 + H0 = 2 * X := by omega
            rw [this]; exact le_trans h1.2 (min_le_right _ _)
      exact hNnotWin (mem_union_left _ (mem_inter.mpr ⟨mem_filter.mpr ⟨hN_in_a0, hgt⟩, hN_in_win⟩))
    have hdiffN : |(N : ℝ) - (N0 : ℝ)| ≤ (H0 : ℝ) := by
      have h1 := mem_Icc.mp hN_in_win
      have h2 : N ≤ N0 + H0 := h1.2.trans (min_le_left _ _)
      rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h1.1))]; exact_mod_cast (show (N : ℤ) - (N0 : ℤ) ≤ (H0 : ℤ) by omega)
    have hblock : ∀ j ∈ range (i0 + 1),
        |(∑ p ∈ (Ioc ⌊Xb j⌋₊ ⌊2 * Xb j⌋₊).filter (fun p => Nat.Prime p ∧ p + 2 ≤ N ∧ y < (maxPrimeFac (N - p) : ℝ)),
            evalStat w (N - p)) -
          Sstar N * (∑ n ∈ (Icc 2 (N - 2)).filter (fun n => N - n ∈ Ioc ⌊Xb j⌋₊ ⌊2 * Xb j⌋₊ ∧ y < (maxPrimeFac n : ℝ)),
            rN N n * evalStat w n / lg ((N - n : ℕ) : ℝ))| ≤ 6 * (X : ℝ) / L ^ M1 := fun j hj => by
      obtain ⟨hXb45, hXbK, hXbX⟩ := hXb_lo j hj
      have hXb_half : (X : ℝ) ^ ((1 : ℝ) / 2) ≤ Xb j :=
        (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (1 : ℝ) / 2 ≤ 4 / 5)).trans hXb45
      have hXb100 : 100 ≤ Xb j := (le_max_right X0_min 100).trans (hX0half.trans hXb_half)
      have hL' : L / 2 ≤ lg (Xb j) := by
        have h := Real.log_le_log (by positivity) hXb_half; rw [Real.log_rpow hXpos] at h; linarith
      have hH0Xb : (H0 : ℝ) ≤ Xb j / 4 := by linarith [hH0_le_3, h4X3, hXb_half]
      have hY2 : 2 ≤ (X : ℝ) / y := (le_div_iff₀ (Real.exp_pos _)).mpr h2yX
      have hdisj : 2 * ((lg (Xb j)) ^ V / Xb j) < 1 / ((lg (Xb j)) ^ U) ^ 2 := by
        have hL'le : lg (Xb j) ≤ L := Real.log_le_log (by linarith) hXbX
        have hQ2 : ((lg (Xb j)) ^ U) ^ 2 ≤ L ^ (2 * U) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith only [hL', hL100] : 0 ≤ lg (Xb j)), Nat.cast_ofNat, mul_comm U 2]
          exact Real.rpow_le_rpow (by linarith only [hL', hL100]) hL'le (by linarith only [hUpos])
        have hLV : (lg (Xb j)) ^ V ≤ L ^ V := Real.rpow_le_rpow (by linarith only [hL', hL100]) hL'le hVpos.le
        rw [lt_div_iff₀ (pow_pos (Real.rpow_pos_of_pos (by linarith only [hL', hL100]) U) 2)]
        have h1 : 2 * ((lg (Xb j)) ^ V / Xb j) * ((lg (Xb j)) ^ U) ^ 2 ≤ 2 * (L ^ V / ((X : ℝ) / (2 * L ^ K))) * L ^ (2 * U) := by gcongr
        have h2 : 2 * (L ^ V / ((X : ℝ) / (2 * L ^ K))) * L ^ (2 * U) = (4 * L ^ (2 * U + V + K)) / (X : ℝ) := by
          have hp : L ^ (2 * U + V + K) = L ^ V * L ^ K * L ^ (2 * U) := by rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
          rw [hp]; field_simp [hXpos.ne', (Real.rpow_pos_of_pos hLpos K).ne']; ring
        have h3 : (4 * L ^ (2 * U + V + K)) / (X : ℝ) < 1 := (div_lt_one hXpos).mpr (by linarith only [hdisjX])
        linarith only [h1, h2, h3]
      have hminor : ‖(∑' n : ℤ, fBlock (Xb j) n * gFun w (Xb j) y N0 ((N : ℤ) - n)) -
          (∫ ϑ in Mset (Xb j) U V ∩ Set.Ico 0 1, expSum (fBlock (Xb j)) ϑ * expSum (gFun w (Xb j) y N0) ϑ *
            cexp (-2 * (Real.pi : ℂ) * Complex.I * ((N : ℤ) : ℂ) * (ϑ : ℂ)))‖ ≤ (X : ℝ) / L ^ M1 := by
        by_contra hgt; push Not at hgt
        exact hNnotWin (mem_union_right _ (mem_biUnion.mpr ⟨w, List.mem_toFinset.mpr hw,
          mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨hN_in_win, hgt⟩⟩⟩))
      exact single_block_error_bound C_ap hCap hgrh C_sing hCsing hsing w (by dsimp only [M1]; linarith) hU_ge hV_ge
        hX16 (by omega) (by have := min_le_right (k * H0) len; omega) (by omega) (by omega)
        hXb100 hXbX hL100 hL' hH0Xb hH0_le_3 hdiffN hN_ord hQy hY2 hdisj hminor has1 has2 has3 has4 has5
    exact prop12_1_combine_blocks w rfl rfl hX16 (by omega) (by omega) hL100 hpolyL hi0_le h2i0_ge
      (prop12_1_smooth_card_le hX16 hL100 hsm_bd) hblock

end
end KcAAS
