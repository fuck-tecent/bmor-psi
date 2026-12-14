import Conjectures.Legendre.RichertWeightFloor.Liu
import Conjectures.Legendre.RichertWeightFloor.LiuPrefix
import Conjectures.Legendre.RichertWeightFloor.BilinearFrequency
import Conjectures.Legendre.RichertWeightFloor.BilinearConvolution
import Conjectures.Legendre.RichertWeightFloor.BilinearScales
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.BilinearRemainder
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.VanDerCorput

section BilinearDyadicPart

open Finset BigOperators MeasureTheory IwaniecLaborde
open scoped FourierTransform

namespace LegendreFloor.Bilinear
noncomputable section


private lemma factor_support {x y τ ε μ b M : ℝ}
    (hx : 1 ≤ x) (hy : x ^ ((1:ℝ)/2 - ε) ≤ y)
    (hτ : 50*ε ≤ τ) (hε : 0 < ε) (he : M = x ^ μ)
    (hμ : μ ≤ 1/2 + b - τ) : M ≤ y * x ^ (b - ε) := by
  have hxp : 0 < x := by linarith
  rw [he]
  calc
    x ^ μ ≤ x ^ ((1:ℝ)/2 - ε) * x ^ (b - ε) := by
      rw [← Real.rpow_add hxp]
      exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    _ ≤ y * x ^ (b - ε) := by gcongr

set_option maxHeartbeats 1600000 in
/-- Localized Cauchy summation on the one-sixth rectangle,
and the second B-process on the remaining shapes. -/
theorem dyadicBound (hLiu : LiuFrequency) (τ ε : ℝ) (hτ : 50*ε ≤ τ) (hτ1 : τ < 1/1000)
    (hε0 : 0 < ε) : DyadicBound τ ε := by
  have hε1 : ε < 1 / 100 := by linarith
  have hL3t : Lemma3TrivProp := lemma3_trivial_bound
  obtain ⟨C₀, hC₀, hliu⟩ := hLiu τ ε hτ hτ1 hε0
  let r : ℕ := ⌈4 / ε⌉₊ + 4
  have hr1 : 1 ≤ r := by dsimp [r]; omega
  let η : ℝ := ε / 20
  have hηpos : 0 < η := by dsimp [η]; linarith only [hε0]
  have hηsmall : η < 1 / 2000 := by dsimp [η]; linarith only [hε1]
  let δ : ℝ := ε / 40
  have hδpos : 0 < δ := by dsimp [δ]; linarith only [hε0]
  let C_pois : ℝ := 4 * (2 * (r : ℝ) / Real.pi) ^ r
  obtain ⟨Ct, hCtpos, hLt⟩ := hL3t (1 / 10) (by norm_num)
  have hLt' : ∀ (M T t : ℝ), 2 ≤ M → M ^ ((11 : ℝ) / 10) ≤ T → T < t → t ≤ 2 * T →
      ‖phiSumBR (phiOrderBR (1 / 10)) M t‖ ≤ Ct * (Real.sqrt (T / M) + 1 / M) := by
    intro M T t hM hT h1 h2
    have : (1 : ℝ) + 1 / 10 = 11 / 10 := by norm_num
    rw [← this] at hT; exact hLt M T t hM hT h1 h2
  obtain ⟨Cd, hCdpos, hdiag⟩ := diag_term_bound η hηpos
  obtain ⟨C5, hC5pos, hL5⟩ := lemma5_circle_integral η hηpos
  obtain ⟨Cl, hClpos, hlog⟩ := natLog_sq_le_rpow η hηpos
  obtain ⟨Cb, hCbpos, hblk⟩ := wide_block_exists
  let X0 : ℝ := max 16 ((1000 : ℝ) ^ (1 / η))
  have hX0pos : 0 < X0 := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let C_triv : ℝ := 2 * (8 * Ct * 64 * Real.sqrt 32)
  let C_circ : ℝ := 2 * C5 * (2 * Ct + Cl * Cb * 1000)
  let C_S : ℝ := max C₀ (Real.sqrt (8 * Cd + max C_triv C_circ))
  let C : ℝ := 8 * C_pois + C_S
  refine ⟨δ, hδpos, C, by positivity, X0, hX0pos,
    fun x y M N a b hx_small hy hy2 hM hN hshape ha hb => ?_⟩
  have hx : 16 ≤ x := (le_max_left _ _).trans hx_small
  have hxpos : 0 < x := by linarith only [hx]
  have hx1 : (1 : ℝ) ≤ x := by linarith only [hx]
  have hy1 : x ^ ((2 : ℝ)/5) ≤ y := (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans hy
  have hypos : 0 < y := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hy1
  have hy_ge1 : 1 ≤ y := (Real.one_le_rpow hx1 (by norm_num)).trans hy1
  have hy_half : y ≤ x / 2 := by
    have hsq : x ^ ((1 : ℝ) / 2) ≤ x / 2 := by
      rw [← Real.sqrt_eq_rpow]
      have h16 : (4 : ℝ) ≤ Real.sqrt x := by
        rw [show (4 : ℝ) = Real.sqrt 16 by norm_num]; exact Real.sqrt_le_sqrt hx
      have hsqx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hxpos.le
      nlinarith only [h16, hsqx]
    exact hy2.trans hsq
  obtain ⟨μ, ν, hm, hn, _, _, hμ, hν, hs⟩ := hshape
  have hMub : (M : ℝ) ≤ y * x ^ (-ε) := by
    simpa only [zero_sub] using factor_support (b := 0) hx1 hy hτ hε0 hm (by linarith)
  rw [← Real.norm_eq_abs]
  have hNub : (N : ℝ) ≤ y * x ^ (-(1 : ℝ) / 4 - ε) :=
    factor_support hx1 hy hτ hε0 hn (by linarith)
  have hxη_ge : (1000 : ℝ) ≤ x ^ η := by
    have h1 : (1000 : ℝ) ^ (1 / η) ≤ x := (le_max_right _ _).trans hx_small
    have h2 := Real.rpow_le_rpow (by positivity) h1 hηpos.le
    rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hηpos.ne', Real.rpow_one] at h2
  let D : ℝ := (M : ℝ) * (N : ℝ)
  by_cases hD_small : 4 * D ≤ y * x ^ (-η)
  · refine (small_product_bound hε0 hε1 rfl hx hy_ge1 hy_half hM hN hD_small a b ha hb).trans ?_
    have hCp : 0 ≤ C_pois := by dsimp [C_pois]; positivity
    have hCS : 0 ≤ C_S := by dsimp [C_S]; positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show C_pois ≤ 8 * C_pois + C_S by linarith only [hCp, hCS]) hypos.le) (by positivity)
  push Not at hD_small
  let H : ℕ := ⌈4 * D / y * x ^ (2 * η)⌉₊
  have h4D_lb : (1000 : ℝ) ≤ 4 * D / y * x ^ (2 * η) := by
    have h1 : x ^ (-η) < 4 * D / y := (lt_div_iff₀ hypos).mpr (by linarith only [hD_small])
    have h2 : x ^ η = x ^ (-η) * x ^ (2 * η) := by rw [← Real.rpow_add hxpos]; congr 1; ring
    have h3 : x ^ η < 4 * D / y * x ^ (2 * η) := by rw [h2]; gcongr
    linarith only [hxη_ge, h3]
  have hH_ge : 1000 ≤ H := by exact_mod_cast (h4D_lb.trans (Nat.le_ceil _))
  have hH2 : 2 ≤ H := by omega
  let H' : ℕ := H - 1
  have hH'1 : 1 ≤ H' := by dsimp [H']; omega
  have hH_lb : 4 * D / y * x ^ (2 * η) ≤ (H : ℝ) := Nat.le_ceil _
  have hH_le : (H : ℝ) ≤ 8 * D / y * x ^ (2 * η) := by
    have h1 : (H : ℝ) < 4 * D / y * x ^ (2 * η) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : 8 * D / y * x ^ (2 * η) = 2 * (4 * D / y * x ^ (2 * η)) := by ring
    linarith only [h1, h4D_lb, h2]
  have hH'_le : (H' : ℝ) ≤ 8 * D / y * x ^ (2 * η) :=
    le_trans (by exact_mod_cast Nat.sub_le H 1) hH_le
  have hH'_le_N : H' ≤ N := by
    have h18 : (8 : ℝ) ≤ x ^ (18 * η) := by
      have : x ^ η ≤ x ^ (18 * η) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hηpos])
      linarith only [hxη_ge, this]
    have h4D_ub : 4 * D / y * x ^ (2 * η) ≤ (N : ℝ) / 2 := by
      have h1 : D / y ≤ (N : ℝ) * x ^ (-ε) := by
        dsimp [D]; rw [div_le_iff₀ hypos]
        calc (M : ℝ) * (N : ℝ) ≤ (y * x ^ (-ε)) * (N : ℝ) := by gcongr
          _ = (N : ℝ) * x ^ (-ε) * y := by ring
      have h2 : x ^ (-ε) * x ^ (2 * η) = (x ^ (18 * η))⁻¹ := by
        rw [← Real.rpow_add hxpos, ← Real.rpow_neg hxpos.le]; congr 1; dsimp [η]; ring
      calc 4 * D / y * x ^ (2 * η) = 4 * (D / y) * x ^ (2 * η) := by ring
        _ ≤ 4 * ((N : ℝ) * x ^ (-ε)) * x ^ (2 * η) := by gcongr
        _ = 4 * (N : ℝ) * (x ^ (-ε) * x ^ (2 * η)) := by ring
        _ = 4 * (N : ℝ) * (x ^ (18 * η))⁻¹ := by rw [h2]
        _ ≤ 4 * (N : ℝ) * (8 : ℝ)⁻¹ := by gcongr
        _ = (N : ℝ) / 2 := by ring
    have hH_lt : (H : ℝ) < (N : ℝ) / 2 + 1 :=
      lt_of_lt_of_le (Nat.ceil_lt_add_one (by positivity)) (by linarith only [h4D_ub])
    have hH_le_N : H ≤ N := by exact_mod_cast (show (H : ℝ) ≤ (N : ℝ) by linarith only [hH_lt, h4D_lb, h4D_ub])
    dsimp [H']; omega
  have hM_lb : (1 / 4) * x ^ ((1 : ℝ) / 4 + 19 * η) ≤ (M : ℝ) := by
    have h1 : y * x ^ (-η) < 4 * (M : ℝ) * (y * x ^ (-(1 : ℝ) / 4 - ε)) :=
      lt_of_lt_of_le hD_small (by dsimp [D]; rw [mul_assoc]; gcongr)
    have h2 : x ^ (-η) < 4 * (M : ℝ) * x ^ (-(1 : ℝ) / 4 - ε) := by
      have : y * x ^ (-η) < y * (4 * (M : ℝ) * x ^ (-(1 : ℝ) / 4 - ε)) := by linarith only [h1]
      exact lt_of_mul_lt_mul_left this hypos.le
    have h3 : x ^ ((1 : ℝ) / 4 + 19 * η) = x ^ (-η) / x ^ (-(1 : ℝ) / 4 - ε) := by
      rw [← Real.rpow_sub hxpos]; congr 1; dsimp [η]; ring
    have h4 : x ^ ((1 : ℝ) / 4 + 19 * η) < 4 * (M : ℝ) := by
      rw [h3, div_lt_iff₀ (Real.rpow_pos_of_pos hxpos _)]; exact h2
    linarith only [h4]
  have hM2 : 2 ≤ M := by
    have h514quarter : (1000 : ℝ) ≤ x ^ ((1 : ℝ) / 4 + 19 * η) := by
      have : x ^ η ≤ x ^ ((1 : ℝ) / 4 + 19 * η) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hηpos])
      linarith only [hxη_ge, this]
    exact_mod_cast (show (2 : ℝ) ≤ (M : ℝ) by linarith only [hM_lb, h514quarter])
  have hDy_ub : D / y ≤ x ^ ((1 : ℝ) / 4) := by
    have hN_quarter : (N : ℝ) ≤ x ^ ((1 : ℝ) / 4) := by
      calc (N : ℝ) ≤ y * x ^ (-(1 : ℝ) / 4 - ε) := hNub
        _ ≤ x ^ ((1 : ℝ) / 2) * x ^ (-(1 : ℝ) / 4 - ε) := by gcongr
        _ = x ^ ((1 : ℝ) / 4 - ε) := by rw [← Real.rpow_add hxpos]; congr 1; ring
        _ ≤ x ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε0])
    dsimp [D]; rw [div_le_iff₀ hypos]
    calc (M : ℝ) * (N : ℝ) ≤ (y * x ^ (-ε)) * x ^ ((1 : ℝ) / 4) :=
          mul_le_mul hMub hN_quarter (Nat.cast_nonneg _) (by positivity)
      _ ≤ (y * 1) * x ^ ((1 : ℝ) / 4) := by
          gcongr; exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith only [hε0])
      _ = x ^ ((1 : ℝ) / 4) * y := by ring
  have hH_quarter : (H : ℝ) ≤ 8 * x ^ ((1 : ℝ) / 4) * x ^ (2 * η) := by
    calc (H : ℝ) ≤ 8 * (D / y) * x ^ (2 * η) := by
          have : 8 * (D / y) * x ^ (2 * η) = 8 * D / y * x ^ (2 * η) := by ring
          linarith only [hH_le, this]
      _ ≤ 8 * x ^ ((1 : ℝ) / 4) * x ^ (2 * η) := by gcongr
  have hH'1_x : (H' : ℝ) + 1 ≤ x := by
    have hcast : (H' : ℝ) + 1 = (H : ℝ) := by dsimp [H']; rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast]
    have h67 : (8 : ℝ) ≤ x ^ ((3 : ℝ) / 4 - 2 * η) := by
      have : x ^ η ≤ x ^ ((3 : ℝ) / 4 - 2 * η) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hηsmall])
      linarith only [hxη_ge, this]
    calc (H : ℝ) ≤ 8 * x ^ ((1 : ℝ) / 4) * x ^ (2 * η) := hH_quarter
      _ ≤ x ^ ((3 : ℝ) / 4 - 2 * η) * x ^ ((1 : ℝ) / 4) * x ^ (2 * η) := by gcongr
      _ = x := by
          rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
          have : (3 : ℝ) / 4 - 2 * η + (1 : ℝ) / 4 + 2 * η = 1 := by ring
          rw [this, Real.rpow_one]
  have hpois := poisson_truncated hε0 hε1 rfl hx hy_ge1 hy_half hM hN hH2 hH_lb hH_quarter a b ha hb
  let Hset : Finset ℤ := (Finset.Icc (-(H' : ℤ)) (H' : ℤ)).filter (· ≠ 0)
  let Sfun : ℝ → ℂ := fun ξ => ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N), ∑ h ∈ Hset,
    ((a m * b n / ((m : ℝ) * (n : ℝ)) : ℝ) : ℂ) * eC ((h : ℝ) * ξ / ((m : ℝ) * (n : ℝ)))
  have hint_main : ‖∫ ξ in (x - y)..x, (fWeight r x y ξ : ℂ) * Sfun ξ‖ ≤ C_S * y * x ^ (-δ) := by
    have hfp := fWeight_props hr1 (x := x) hypos
    have hle : ‖∫ ξ in (x - y)..x, (fWeight r x y ξ : ℂ) * Sfun ξ‖ ≤
        ∫ _ in (x - y)..x, C_S * x ^ (-δ) :=
      intervalIntegral.norm_integral_le_of_norm_le (by linarith only [hypos] : x - y ≤ x)
        (Filter.Eventually.of_forall fun ξ hξ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hfp.1 ξ)]
          have hξ₀ : x/2 ≤ ξ := by linarith only [hξ.1, hy_half]
          have hS_ub : ‖Sfun ξ‖ ≤ C_S * x ^ (-δ) := by
            by_cases hnarrow : ν ≤ 1/6 - τ ∧ 7/10 ≤ μ + 2*ν
            · exact (hliu hx hxη_ge hy hξ₀ hξ.2 hM2 hN hH'1 hH'_le_N hm hn hμ
                hnarrow.1 hnarrow.2 hH'_le a b ha hb).trans
                (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
            have hwide : μ + 2*ν ≤ 3/4 - τ ∨
                ∃ r : ℕ, (r = 4 ∨ r = 5) ∧ GoodOrder τ μ ν r := by
              rcases hs with h | h
              · have hu := lt_of_not_ge (fun hu => hnarrow ⟨h, hu⟩)
                exact Or.inl (by linarith only [hu, hτ1])
              · exact h
            exact (frequency_bound hCtpos hCdpos hC5pos hClpos hCbpos hε0 hτ hτ1
              hLt' hdiag hL5 hlog hblk hx hxη_ge hy hξ₀ hξ.2 hM2 hN hH'1 hH'_le_N
              hMub hm hn hμ hν hwide hH'_le hH'1_x a b ha hb).trans
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
          calc fWeight r x y ξ * ‖Sfun ξ‖ ≤ 1 * (C_S * x ^ (-δ)) :=
                mul_le_mul (hfp.2.1 ξ) hS_ub (norm_nonneg _) zero_le_one
            _ = C_S * x ^ (-δ) := one_mul _)
        intervalIntegrable_const
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    have hlen : x - (x - y) = y := by ring
    rw [hlen] at hle; linarith only [hle]
  have hfinal := norm_le_norm_add_norm_sub'
    ((∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
      a m * b n * remA (fWeight r x y) ⌊x⌋₊ (m * n) (y / 2) : ℝ) : ℂ)
    (∫ ξ in (x - y)..x, (fWeight r x y ξ : ℂ) * Sfun ξ)
  rw [Complex.norm_real] at hfinal
  have hcomb : ‖∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
      a m * b n * remA (fWeight r x y) ⌊x⌋₊ (m * n) (y / 2)‖ ≤ (8 * C_pois + C_S) * y * x ^ (-δ) := by
    linarith only [hfinal, hint_main, hpois]
  exact hcomb

end
end LegendreFloor.Bilinear

end BilinearDyadicPart

section BilinearPart

namespace LegendreFloor.Bilinear

/-- Smoothed remainder for a single divisor-bounded arithmetic convolution with
the two factor lengths satisfying the admissible pointwise support condition. -/
theorem smoothBound (τ ε : ℝ) (hτ0 : 0 < τ) (hτ1 : τ < 1/1000)
    (hε0 : 0 < ε) (hε1 : ε < τ/100) (J : ℕ) : SmoothBound τ ε J :=
  smoothBound_of_dyadic τ ε hτ0 hτ1 hε0 hε1 J
    (dyadicBound liu_frequency (τ/2) ε (by linarith) (by linarith) hε0)

end LegendreFloor.Bilinear

end BilinearPart
