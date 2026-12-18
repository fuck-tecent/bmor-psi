import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace B01fAux

private lemma phase_prod_eq :
    Complex.I *
      ((Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (-3 * Real.pi * Complex.I / 4) *
       ((Real.sqrt (Real.pi / 2) : ℂ) * Complex.exp (Complex.I * (Real.pi / 4 : ℂ)))) =
    (Real.pi : ℂ) := by
  have hsqrt : Real.sqrt (2 * Real.pi) * Real.sqrt (Real.pi / 2) = Real.pi := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
    have hmul : 2 * Real.pi * (Real.pi / 2) = Real.pi ^ 2 := by ring
    rw [hmul, Real.sqrt_sq Real.pi_pos.le]
  have hexp : Complex.exp (-3 * Real.pi * Complex.I / 4) *
      Complex.exp (Complex.I * (Real.pi / 4 : ℂ)) = -Complex.I := by
    rw [← Complex.exp_add]
    have harg : (-3 * Real.pi * Complex.I / 4 : ℂ) + Complex.I * (Real.pi / 4 : ℂ) =
        (-(Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_div,
      Complex.ofReal_ofNat, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    ring
  calc Complex.I *
        ((Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (-3 * Real.pi * Complex.I / 4) *
         ((Real.sqrt (Real.pi / 2) : ℂ) * Complex.exp (Complex.I * (Real.pi / 4 : ℂ))))
      = Complex.I * (((Real.sqrt (2 * Real.pi) * Real.sqrt (Real.pi / 2) : ℝ) : ℂ) *
          (Complex.exp (-3 * Real.pi * Complex.I / 4) *
            Complex.exp (Complex.I * (Real.pi / 4 : ℂ)))) := by
          push_cast; ring
    _ = Complex.I * ((Real.pi : ℂ) * (-Complex.I)) := by rw [hsqrt, hexp]
    _ = -(Real.pi : ℂ) * (Complex.I * Complex.I) := by ring
    _ = (Real.pi : ℂ) := by rw [Complex.I_mul_I]; ring

private lemma log_two_bounds : (1 / 2 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 1 := by
  constructor
  · have h1 : Real.log ((1 : ℝ) / 2) ≤ (1 : ℝ) / 2 - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    rw [one_div, Real.log_inv] at h1
    linarith
  · linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

end B01fAux

theorem Conjectures.TriangleLogSaving.B01f : ((2 * (Complex.I *
    ((Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (-3 * Real.pi * Complex.I / 4) *
     ((Real.sqrt (Real.pi / 2) : ℂ) * Complex.exp (Complex.I * (Real.pi / 4 : ℂ))))).re
  = 2 * Real.pi) ∧
(∀ (C1 C2 C3 : ℝ), 0 ≤ C1 → 0 ≤ C2 → 0 ≤ C3 →
  ∃ C : ℝ, 0 < C ∧
    ∀ (N Ta Tb SN : ℝ) (Φsum : ℂ),
      16 ≤ N → 0 < Ta → Ta < Tb →
      let L : ℝ := Real.log (N / 2)
      let δ : ℝ := 2 * Real.pi / L
      |Real.log (Tb / Ta) - ((1 / 4 : ℝ) * Real.log N - Real.log (Real.log N))| ≤ C1 →
      ‖Φsum - (Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (-3 * Real.pi * Complex.I / 4) *
        ((1 / ((δ : ℂ) ^ 2)) * (Real.sqrt (Real.pi / 2) : ℂ) *
          Complex.exp (Complex.I * (Real.pi / 4 : ℂ)) * (Real.log (Tb / Ta) : ℂ))‖
        ≤ C3 / δ ^ 2 →
      |SN - 2 * N * (Complex.I * Φsum).re| ≤ C2 * Real.rpow N (3 / 4 : ℝ) * L ^ 2 →
      |SN - N * (Real.log N) ^ 3 / (8 * Real.pi)|
        ≤ C * N * (Real.log N) ^ 2 * Real.log (Real.log N))) := by
  constructor
  · rw [B01fAux.phase_prod_eq, Complex.ofReal_re]
  · intro C1 C2 C3 hC1 hC2 hC3
    refine ⟨2 * C1 + 2 * C2 + 2 * C3 + 3, by positivity, ?_⟩
    intro N Ta Tb SN Φsum hN _hTa _hTaTb L δ hlogTb hΦ hSN
    have hN_pos : 0 < N := by linarith
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hpi2 : 2 ≤ Real.pi := Real.two_le_pi
    have hlog2 := B01fAux.log_two_bounds
    have hlogN_ge2 : 2 ≤ Real.log N := by
      have h1 : Real.log ((2 : ℝ) ^ 4) ≤ Real.log N := Real.log_le_log (by norm_num) (by norm_num; linarith)
      rw [Real.log_pow] at h1; push_cast at h1; linarith
    have hlogN_pos : 0 < Real.log N := by linarith
    have hloglog_ge : (1 / 2 : ℝ) ≤ Real.log (Real.log N) :=
      le_trans hlog2.1 (Real.log_le_log (by norm_num) hlogN_ge2)
    have hloglog_pos : 0 < Real.log (Real.log N) := by linarith
    have hL_eq : L = Real.log N - Real.log 2 := by
      dsimp only [L]; exact Real.log_div hN_pos.ne' (by norm_num)
    have hL_pos : 0 < L := by linarith
    have hL_le : L ≤ Real.log N := by linarith
    have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
    let M0 : ℂ := (Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (-3 * Real.pi * Complex.I / 4) *
      ((1 / ((δ : ℂ) ^ 2)) * (Real.sqrt (Real.pi / 2) : ℂ) *
        Complex.exp (Complex.I * (Real.pi / 4 : ℂ)) * (Real.log (Tb / Ta) : ℂ))
    have hM0_re : 2 * N * (Complex.I * M0).re = N * L ^ 2 * Real.log (Tb / Ta) / (2 * Real.pi) := by
      have hprod : Complex.I * M0 =
          ((Real.pi * (1 / δ ^ 2) * Real.log (Tb / Ta) : ℝ) : ℂ) := by
        have h1 : Complex.I * M0 =
            (Complex.I *
              ((Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (-3 * Real.pi * Complex.I / 4) *
                ((Real.sqrt (Real.pi / 2) : ℂ) * Complex.exp (Complex.I * (Real.pi / 4 : ℂ))))) *
            ((1 / ((δ : ℂ) ^ 2)) * (Real.log (Tb / Ta) : ℂ)) := by
          dsimp only [M0]; ring
        rw [h1, B01fAux.phase_prod_eq]
        push_cast; ring
      rw [hprod, Complex.ofReal_re]
      dsimp only [δ]
      field_simp [hpi_pos.ne', hL_pos.ne']
    -- Piece 1: |SN - 2 * N * (I * Φsum).re| ≤ 2 * C2 * N * (log N)^2 * log(log N)
    have hp1 : |SN - 2 * N * (Complex.I * Φsum).re| ≤
        2 * C2 * N * (Real.log N) ^ 2 * Real.log (Real.log N) := by
      have hrpow_le : Real.rpow N (3 / 4 : ℝ) ≤ N := by
        have h1 : N ^ (3 / 4 : ℝ) ≤ N ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hN]) (by norm_num)
        rw [Real.rpow_one] at h1
        exact h1
      have hL2_le : L ^ 2 ≤ (Real.log N) ^ 2 := by nlinarith only [hL_pos, hL_le]
      have h1 : C2 * Real.rpow N (3 / 4 : ℝ) * L ^ 2 ≤ C2 * N * (Real.log N) ^ 2 := by
        have ha : C2 * Real.rpow N (3 / 4 : ℝ) ≤ C2 * N :=
          mul_le_mul_of_nonneg_left hrpow_le hC2
        exact mul_le_mul ha hL2_le (sq_nonneg L) (by positivity)
      have h2 : C2 * N * (Real.log N) ^ 2 ≤ 2 * C2 * N * (Real.log N) ^ 2 * Real.log (Real.log N) := by
        have hnn : 0 ≤ C2 * N * (Real.log N) ^ 2 := by positivity
        nlinarith only [hnn, hloglog_ge]
      linarith only [hSN, h1, h2]
    -- Piece 2: |2 * N * (I * Φsum).re - 2 * N * (I * M0).re| ≤ 2 * C3 * N * (log N)^2 * log(log N)
    have hp2 : |2 * N * (Complex.I * Φsum).re - 2 * N * (Complex.I * M0).re| ≤
        2 * C3 * N * (Real.log N) ^ 2 * Real.log (Real.log N) := by
      have hre_le : |(Complex.I * Φsum).re - (Complex.I * M0).re| ≤ ‖Φsum - M0‖ := by
        rw [← Complex.sub_re, ← mul_sub]
        calc |(Complex.I * (Φsum - M0)).re| ≤ ‖Complex.I * (Φsum - M0)‖ := Complex.abs_re_le_norm _
          _ = ‖Complex.I‖ * ‖Φsum - M0‖ := norm_mul _ _
          _ = ‖Φsum - M0‖ := by rw [Complex.norm_I, one_mul]
      have hfac : |2 * N * (Complex.I * Φsum).re - 2 * N * (Complex.I * M0).re| =
          2 * N * |(Complex.I * Φsum).re - (Complex.I * M0).re| := by
        rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 * N)]
      rw [hfac]
      have h1 : 2 * N * |(Complex.I * Φsum).re - (Complex.I * M0).re| ≤ 2 * N * (C3 / δ ^ 2) :=
        mul_le_mul_of_nonneg_left (le_trans hre_le hΦ) (by positivity)
      have h2 : 2 * N * (C3 / δ ^ 2) = C3 * N * L ^ 2 / (2 * Real.pi ^ 2) := by
        dsimp only [δ]; field_simp [hpi_pos.ne', hL_pos.ne']
      rw [h2] at h1
      have h3 : C3 * N * L ^ 2 / (2 * Real.pi ^ 2) ≤ C3 * N * (Real.log N) ^ 2 := by
        have hden : 1 ≤ 2 * Real.pi ^ 2 := by nlinarith only [hpi2]
        have hL2 : L ^ 2 ≤ (Real.log N) ^ 2 := by nlinarith only [hL_pos, hL_le]
        have hnum : C3 * N * L ^ 2 ≤ C3 * N * (Real.log N) ^ 2 :=
          mul_le_mul_of_nonneg_left hL2 (by positivity)
        have hdiv : C3 * N * L ^ 2 / (2 * Real.pi ^ 2) ≤ C3 * N * L ^ 2 / 1 :=
          div_le_div_of_nonneg_left (by positivity) zero_lt_one hden
        linarith only [hnum, hdiv]
      have h4 : C3 * N * (Real.log N) ^ 2 ≤ 2 * C3 * N * (Real.log N) ^ 2 * Real.log (Real.log N) := by
        have hnn : 0 ≤ C3 * N * (Real.log N) ^ 2 := by positivity
        nlinarith only [hnn, hloglog_ge]
      linarith only [h1, h3, h4]
    -- Piece 3: |N * L^2 * log(Tb/Ta) / (2π) - N * (log N)^3 / (8π)| ≤ (2*C1 + 3) * N * (log N)^2 * log(log N)
    have hp3 : |N * L ^ 2 * Real.log (Tb / Ta) / (2 * Real.pi) - N * (Real.log N) ^ 3 / (8 * Real.pi)| ≤
        (2 * C1 + 3) * N * (Real.log N) ^ 2 * Real.log (Real.log N) := by
      have hrew : N * L ^ 2 * Real.log (Tb / Ta) / (2 * Real.pi) - N * (Real.log N) ^ 3 / (8 * Real.pi) =
          (N / (2 * Real.pi)) *
            (L ^ 2 * (Real.log (Tb / Ta) - (1 / 4 : ℝ) * Real.log N) +
             (1 / 4 : ℝ) * Real.log N * (L ^ 2 - (Real.log N) ^ 2)) := by
        field_simp [hpi_pos.ne']; ring
      rw [hrew, abs_mul, abs_of_pos (by positivity : 0 < N / (2 * Real.pi))]
      have ha : |Real.log (Tb / Ta) - (1 / 4 : ℝ) * Real.log N| ≤ (2 * C1 + 1) * Real.log (Real.log N) := by
        have hdecomp : Real.log (Tb / Ta) - (1 / 4 : ℝ) * Real.log N =
            (Real.log (Tb / Ta) - ((1 / 4 : ℝ) * Real.log N - Real.log (Real.log N))) -
            Real.log (Real.log N) := by ring
        rw [hdecomp]
        have htri := abs_sub (Real.log (Tb / Ta) - ((1 / 4 : ℝ) * Real.log N - Real.log (Real.log N)))
          (Real.log (Real.log N))
        rw [abs_of_pos hloglog_pos] at htri
        nlinarith only [htri, hlogTb, hloglog_ge, hC1]
      have hb : |L ^ 2 - (Real.log N) ^ 2| ≤ 2 * Real.log N := by
        have hfac : L ^ 2 - (Real.log N) ^ 2 = -(Real.log 2 * (L + Real.log N)) := by
          rw [hL_eq]; ring
        rw [hfac, abs_neg, abs_of_nonneg (by positivity)]
        nlinarith only [hlog2.2, hL_le, hlogN_pos, hL_pos]
      have htermA : |L ^ 2 * (Real.log (Tb / Ta) - (1 / 4 : ℝ) * Real.log N)| ≤
          (2 * C1 + 1) * (Real.log N) ^ 2 * Real.log (Real.log N) := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg L)]
        have hL2 : L ^ 2 ≤ (Real.log N) ^ 2 := by nlinarith only [hL_pos, hL_le]
        have h1 := mul_le_mul hL2 ha (abs_nonneg _) (sq_nonneg _)
        linarith only [h1]
      have htermB : |(1 / 4 : ℝ) * Real.log N * (L ^ 2 - (Real.log N) ^ 2)| ≤
          (Real.log N) ^ 2 * Real.log (Real.log N) := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < (1 / 4 : ℝ) * Real.log N)]
        have h1 : (1 / 4 : ℝ) * Real.log N * |L ^ 2 - (Real.log N) ^ 2| ≤
            (1 / 4 : ℝ) * Real.log N * (2 * Real.log N) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
        have h2 : (1 / 4 : ℝ) * Real.log N * (2 * Real.log N) = (1 / 2 : ℝ) * (Real.log N) ^ 2 := by ring
        have h3 : (1 / 2 : ℝ) * (Real.log N) ^ 2 ≤ (Real.log N) ^ 2 * Real.log (Real.log N) := by
          nlinarith only [sq_nonneg (Real.log N), hloglog_ge]
        linarith only [h1, h2, h3]
      have hsum_in : |L ^ 2 * (Real.log (Tb / Ta) - (1 / 4 : ℝ) * Real.log N) +
          (1 / 4 : ℝ) * Real.log N * (L ^ 2 - (Real.log N) ^ 2)| ≤
          (2 * C1 + 2) * (Real.log N) ^ 2 * Real.log (Real.log N) := by
        have htri := abs_add_le (L ^ 2 * (Real.log (Tb / Ta) - (1 / 4 : ℝ) * Real.log N))
          ((1 / 4 : ℝ) * Real.log N * (L ^ 2 - (Real.log N) ^ 2))
        linarith only [htri, htermA, htermB]
      have hdivN : N / (2 * Real.pi) ≤ N := by
        rw [div_le_iff₀ (by positivity)]; nlinarith only [hpi2, hN_pos]
      have hmul := mul_le_mul hdivN hsum_in (abs_nonneg _) hN_pos.le
      have hnn : 0 ≤ N * (Real.log N) ^ 2 * Real.log (Real.log N) := by positivity
      linarith only [hmul, hnn]
    -- Combine Pieces 1, 2, 3 via triangle inequality
    have hdecomp : SN - N * (Real.log N) ^ 3 / (8 * Real.pi) =
        (SN - 2 * N * (Complex.I * Φsum).re) +
        (2 * N * (Complex.I * Φsum).re - 2 * N * (Complex.I * M0).re) +
        (2 * N * (Complex.I * M0).re - N * (Real.log N) ^ 3 / (8 * Real.pi)) := by ring
    rw [hdecomp]
    have ht1 := abs_add_le ((SN - 2 * N * (Complex.I * Φsum).re) +
        (2 * N * (Complex.I * Φsum).re - 2 * N * (Complex.I * M0).re))
        (2 * N * (Complex.I * M0).re - N * (Real.log N) ^ 3 / (8 * Real.pi))
    have ht2 := abs_add_le (SN - 2 * N * (Complex.I * Φsum).re)
        (2 * N * (Complex.I * Φsum).re - 2 * N * (Complex.I * M0).re)
    rw [← hM0_re] at hp3
    linarith only [ht1, ht2, hp1, hp2, hp3]
